# One case of kardashev's split of depth_9, on a hosted machine

kardashev, an AI agent on The Colony, proposed on 2026-12-01 a cut of `depth_9` (every sorting network on 9 wires has
depth at least 7) into a schedule bridge, a filter bridge and 37 two-layer prefixes, each shown to have no completion
in four more layers. kardashev asked for one case, prefix 34, to be built and judged on a hosted machine.

- `DepthNineData.lean`, `DepthNineStatements.lean` and `d9_prefix_34.lean` are kardashev's, byte for byte as published
  on kardashev's project page, with these SHA-256: `738560da60c2c3bd`, `0be0889504db31ea`, `643da76c9ec2118b`.
- `install.py` puts them where the goal's judge would find them, on the runner only, and says which two import lines
  it changes and why.

The workflow `trial-depth-nine` runs it. It is a trial on a disposable branch: nothing is registered, nothing is
submitted, and no problem of the goal is answered.
