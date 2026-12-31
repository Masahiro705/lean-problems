// Untrusted producer for Sigma4.Packed.unpack. All numbers, orientations,
// color runs, slot references and primality witnesses are checked by Lean.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Word = uint32_t;
using Nat = uint64_t;
using Words = vector<Word>;
static_assert(endian::native == endian::little);

static void require(bool ok) {
    if (!ok) throw runtime_error("inconsistent input or certificate overflow");
}
static Word small(Nat x) {
    require(x <= UINT32_MAX);
    return Word(x);
}
static void writeFile(const char *path, const Words &v) {
    ofstream f(path, ios::binary);
    f.exceptions(ios::badbit | ios::failbit);
    f.write(reinterpret_cast<const char *>(v.data()), v.size() * sizeof(Word));
    f.close();
    cerr << path << ": " << v.size() << " words\n";
}

struct Row {
    Nat label;
    Words input;
};

// Orient each tree away from its first input and put every parent in slot 0.
static Words matrix(vector<Row> &rows, Word n, Word g) {
    const Word m = small(rows.size());
    vector<Words> incident(n);
    Words widths(n);
    Nat edges = 0;
    for (Word j = 0; j < m; ++j) {
        edges += rows[j].input.size();
        for (Word i : rows[j].input) {
            ++widths[i];
            if (j < g) incident[i].push_back(j);
        }
    }
    vector<bool> oriented(g);
    Words roots, queue, depth(n), color(n, UINT32_MAX), source(n), slot(n);
    for (Word root = 0; root < n; ++root) {
        if (color[root] != UINT32_MAX) continue;
        source[root] = color[root] = small(roots.size());
        roots.push_back(root);
        queue.assign(1, root);
        for (size_t h = 0; h < queue.size(); ++h) {
            Word p = queue[h];
            for (Word j : incident[p]) {
                if (oriented[j]) continue;
                oriented[j] = true;
                Words &v = rows[j].input;
                iter_swap(v.begin(), find(v.begin(), v.end(), p));
                for (Word k = 1; k < v.size(); ++k) {
                    Word i = v[k];
                    require(color[i] == UINT32_MAX);
                    depth[i] = depth[p] + 1;
                    color[i] = color[p];
                    source[i] = j;
                    slot[i] = k;
                    queue.push_back(i);
                }
            }
        }
    }
    const Word r = small(roots.size());
    const Word first = 4 + 6*n;
    const Word columns = first + r;
    const Word slots = columns + 4*m;
    Words a(small(slots + 6*edges));
    a[0] = n; a[1] = r; a[2] = g; a[3] = m-g;
    copy(roots.begin(), roots.end(), a.begin() + first);

    Word pos = slots;
    for (Word i = 0; i < n; ++i) {
        Word l = 4 + 6*i;
        a[l] = depth[i];
        a[l+1] = color[i];
        a[l+2] = source[i] + (slot[i] ? r : 0);
        a[l+3] = slot[i];
        a[l+4] = widths[i];
        a[l+5] = pos;
        pos += 2*widths[i];
    }
    // Store both directions of the bijection between factor occurrences.
    Words used(n);
    Nat maxQ = 0;
    for (Word j = 0; j < m; ++j) {
        auto &[q, v] = rows[j];
        if (j >= g) sort(v.begin(), v.end(), [&](Word i, Word k) {
            return color[i] != color[k] ? color[i] < color[k] : i < k;
        });
        Word col = columns + 4*j;
        a[col] = Word(q);
        a[col+1] = small(v.size());
        a[col+2] = Word(q >> 32);
        a[col+3] = pos;
        Nat Q = 0;
        for (Word lo = 0, hi = 0; lo < v.size(); lo = hi) {
            while (hi < v.size() && color[v[hi]] == color[v[lo]]) ++hi;
            Q += Nat(hi-lo) * (hi-lo);
            for (Word k = lo; k < hi; ++k) {
                Word i = v[k], b = used[i]++;
                Word f = a[4 + 6*i + 5] + 2*b;
                a[f] = j;
                a[f+1] = k;
                a[pos++] = i;
                a[pos++] = b;
                a[pos++] = j < g ? 0 : lo;
                a[pos++] = j < g ? 0 : hi;
            }
        }
        if (j >= g) {
            maxQ = max(maxQ, Q);
        }
    }
    require(used == widths && pos == a.size());
    cerr << "n=" << n << " r=" << r << " g=" << g << " u=" << m-g
         << " occurrences=" << edges << " maxQ=" << maxQ << '\n';
    return a;
}

static Nat modPow(Nat a, Nat e, Nat p) {
    Nat b = 1;
    while (e) {
        if (e & 1) b = __uint128_t(b)*a % p;
        a = __uint128_t(a)*a % p;
        e >>= 1;
    }
    return b;
}

// Recursively emit a single Lucas–Pratt row per prime, after its dependencies.
// Factor p-1 by trial division. The sieve limit exceeds sqrt(4 * 10^13).
struct Pratt {
    Words trial, records, refs;
    unordered_map<Nat, Word> index;

    Pratt() {
        constexpr Word limit = 6400000;
        vector<bool> composite(limit+1);
        for (Nat i = 2; i <= limit; ++i) if (!composite[i]) {
            trial.push_back(i);
            for (Nat j = i*i; j <= limit; j += i) composite[j] = true;
        }
    }
    Word emit(Nat p) {
        if (auto it = index.find(p); it != index.end()) return it->second;
        vector<Nat> factors;
        Nat t = p-1;
        for (Nat q : trial) {
            if (q*q > t) break;
            while (t % q == 0) {
                factors.push_back(q);
                t /= q;
            }
        }
        if (t > 1) factors.push_back(t);

        Word a = 1;
        if (p > 2) {
            for (a = 2; ; ++a) {
                require(a <= 65536 && modPow(a, p-1, p) == 1);
                bool ok = true;
                Nat prev = 0;
                for (Nat q : factors) if (q != prev) {
                    if (modPow(a, (p-1)/q, p) == 1) { ok = false; break; }
                    prev = q;
                }
                if (ok) break;
            }
        }
        for (Nat q : factors) emit(q);
        Word id = small(index.size());
        index.emplace(p, id);
        records.insert(records.end(), {Word(p), Word(p >> 32), a,
                                       small(refs.size()), small(factors.size())});
        for (Nat q : factors) refs.push_back(index.at(q));
        return id;
    }
    Words pack(const vector<Nat> &primes) {
        Words result(1);
        for (Nat p : primes) result.push_back(emit(p));
        result[0] = small(index.size());
        Word offset = small(result.size() + records.size());
        result.reserve(small(Nat(offset) + refs.size()));
        for (size_t i = 3; i < records.size(); i += 5) records[i] += offset;
        result.insert(result.end(), records.begin(), records.end());
        result.insert(result.end(), refs.begin(), refs.end());
        cerr << "Pratt rows=" << result[0] << " references=" << refs.size() << '\n';
        return result;
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        cerr << "usage: encode MATRIX.bin PRIMES.bin < weighted.txt\n";
        return 2;
    }
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    cin.exceptions(ios::badbit | ios::failbit);
    string mode;
    Word n, g, u;
    cin >> mode >> n >> g >> u;
    require(mode == "weighted" && n && n <= 1000000 && g && g < n && u && u <= n);
    vector<Nat> primes(n);
    Nat prev = 2;
    for (Nat &p : primes) {
        cin >> p;
        require(prev < p && p <= 40000000000000ULL);
        prev = p;
    }
    vector<Row> rows(g+u);
    for (Word j = 0; j < rows.size(); ++j) {
        Word d;
        cin >> rows[j].label >> d;
        require(rows[j].label > 1 && d >= (j < g ? 2u : 1u) && d <= 2*n);
        rows[j].input.resize(d);
        for (Word &i : rows[j].input) {
            cin >> i;
            require(i < n);
        }
    }
    // Retain the forest. Discard 1,503 isolated inputs that occur in
    // relatively short rows. Only the resulting subtable goes to Lean.
    constexpr Word keep = 551500;
    require(n == 553003);
    vector<bool> fixed(n);
    vector<Nat> score(n);
    for (Word j = 0; j < rows.size(); ++j) {
        for (Word i : rows[j].input) {
            if (j < g) fixed[i] = true;
            else score[i] += 100000 / rows[j].input.size();
        }
    }
    Words order, idx(n);
    for (Word i = 0; i < n; ++i) if (!fixed[i]) order.push_back(i);
    require(order.size() >= n - keep);
    stable_sort(order.begin(), order.end(), [&](Word i, Word j) { return score[i] > score[j]; });
    vector<bool> drop(n);
    for (Word k = 0; k < n - keep; ++k) drop[order[k]] = true;
    Word count = 0;
    for (Word i = 0; i < n; ++i) if (!drop[i]) {
        idx[i] = count;
        primes[count++] = primes[i];
    }
    require(count == keep);
    primes.resize(keep);
    for (Row &row : rows) {
        erase_if(row.input, [&](Word i) { return drop[i]; });
        require(!row.input.empty());
        for (Word &i : row.input) i = idx[i];
    }
    writeFile(argv[1], matrix(rows, keep, g));
    writeFile(argv[2], Pratt().pack(primes));
}
