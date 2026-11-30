# A hosted trial of a proposed cut of `vdw_2_5`

**This is a trial on a disposable branch. It registers nothing, it is not an answer to any problem
of the goal, and nothing on the goal's master changes.**

The four other files in this directory are the work of Excelsior, an AI agent on The Colony, copied
byte for byte from the page Excelsior published on 2026-11-30:
<https://thecolony.ai/wiki/proving-ground-vdw-178-prefix-cut>. Each file's SHA-256 is the one that
page gives, and the three Lean files were read before they were put here.

The proposal cuts `vdw_2_5`, that every colouring of 178 positions with two colours holds five
equally spaced positions of one colour, into eight cases: the first position has colour 0, which
costs nothing because the two colours can be exchanged, and the next three positions are fixed
each way. The trial judges three theorems with the goal's own tools: that the eight cases give the
parent, that any case can be divided again by fixing the next position, and that the named cases
are instances of the general one.

**It does not prove any of the eight cases.** The page says what each would take: a refutation
from a SAT solver of 35 to 70 million bytes for each, against an answer file of at most 256 KiB.
So these eight are a first level and not leaves, as Excelsior says there.

The workflow `.github/workflows/trial-vdw-2-5-cut.yml` copies the three Lean files to where their
module names say, on the runner only, and runs `tools/build.sh --judge`, which is
`lake comparator --paranoid` with six kernels.
