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
joining distinct components. Among the retained inputs, 119,425 occur
only in the first source, 171,321 only in the second and 262,257 in both.
No step of the proof depends on the search heuristic or on minimality.

## Conversion and verification

The encoder orients the forest, constructs inverse incidence maps,
sorts residual rows by tree color, and supplies Lucas witnesses.
The weight generator appends 98,304 integers. The two resulting files
are identified by packed.sha256. Their entire contents are embedded as
printable data in Lean. Hashes check reproducibility. The mathematical
checks use the actual data and never infer an equality from a digest.

Run the audit from the parent directory as described in its README.
