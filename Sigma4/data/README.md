# Numerical witness

Concatenate the numbered parts in lexicographic order. The result is a single
19,441,332-byte Zstandard stream. The split is for transport only.

    cat chunks/w??? > weighted.txt.zst
    sha256sum -c input.sha256
    zstd -dc weighted.txt.zst | head -1

The first line gives the mode, number of primes, number of selected rows and
number of residual rows. It is followed by the strictly increasing primes
and then the selected rows followed by the residual rows. A row contains a
factor label, its number of occurrences, and that many zero-based prime
indices. Repetition encodes multiplicity. The factor 2 is included.

## Sources and changes

The inputs are numerical facts selected and reorganized from two sources.

- magna, [sigma4-noninjectivity](https://github.com/magna2645/sigma4-noninjectivity/tree/9c7f0b21626408b94371b42453cdb8e48aa37bdc) (3,515,085 primes).
- Yuuki Miwa, [Equal sums of fourth powers of divisors](https://hexagonmath.org/2612.11545v1), v1, accompanying numerical data (3,340,171 primes), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The union contains 5,478,950 primes. Overlapping primes use the first
factorization. We discarded the original grouping, removed inputs bearing
rare factors, and formed a new forest by favoring low even degrees while
joining distinct components. Among the 553,003 candidates in the stored table, 119,425 occur
only in the first source, 171,321 only in the second and 262,257 in both.
No step of the proof depends on the search heuristic or on minimality.

## The 551,500-prime subtable

The encoder omits 1,503 inputs that occur in no selected row. For each
eligible input the score is the sum of floor(100000/d) over its factor
occurrences in residual rows of original size d. Remove the highest scores,
breaking ties by increasing input index. This deterministic selection
leaves all central rows unchanged. The full source stream stays available
for comparison with the earlier proof.

## Conversion and verification

The encoder orients the forest, constructs both incidence maps, sorts
residual rows by tree color, and supplies Lucas certificates. It emits
two word arrays, identified by packed.sha256. The reports and all
prediction coefficients are derived directly in Lean. There are no
auxiliary slope or weight tables. The packed data are embedded as
printable strings. The hashes protect transport only.

Run the audit from the parent directory as described in its README.
