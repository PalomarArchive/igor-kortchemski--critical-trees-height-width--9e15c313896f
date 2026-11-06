# Reused code and provenance

The following files are adapted from Igor Kortchemski's
[Bienaymé–Galton–Watson Trees](https://github.com/igor-kortchemski/Bienayme-Galton-Watson-Trees)
development (local name `BGW-formalization`), under Apache-2.0. This predecessor
is also identified in `formalization.yaml` under `related_formalizations`. The full source license is
preserved in [LICENSES/BGW-Apache-2.0.txt](LICENSES/BGW-Apache-2.0.txt).
The local snapshot includes uncommitted source; the content hashes identify the
exact originals without claiming that the current Git commit contains them.

- `CriticalTrees/Tree/Basic.lean` from `BGW/Tree.lean`, source SHA-256 `5c6c85b363e7b5dd8f68194564e065950e0784aeda2c3cc2e671a935cd45a96c`.
- `CriticalTrees/Tree/Vertices.lean` from `BGW/Tree/Vertices.lean`, source SHA-256 `efcc9a31eb6ee01dfdb9cc612e25f3b7ff39b29b6ca09e5f30640c07be0a3b6d`.
- `CriticalTrees/Tree/Finite.lean` from `BGW/Tree/Finite.lean`, source SHA-256 `db3e07bdea2b9fdabf0dd9e80c6f8c462b0851d8361e5599bfc43e412336e926`.

Adaptation changes the namespace to `CriticalTrees`, changes local imports,
and adds project-specific geometry and correspondence lemmas as documented in
the coverage report. This notice does not select a license for the manuscript
or for other project material.

- `CriticalTrees/Tree/Fringe.lean` adapted from `BGW/Tree/Fringe.lean`, source SHA-256 `47907d2576bacbd22f8c8ca9aae9d7bcec0f253a29bbb6d51f8280f05933ec5c`.

- `CriticalTrees/Tree/DFS.lean` adapted from `BGW/Tree/DFS.lean`, source SHA-256 `22c55692deba19426526581597225c9d7c94615a69075522e8f7b534d823ccee`.

## Constructed-law dependency snapshot

- `CriticalTrees/GeneratingFunction.lean` from `BGW/GeneratingFunction.lean`, source SHA-256 `c84c88aaaf2307ccb4685bfc3f50dd5ca9769771ed75b9ba9ae96d75f1b0fb3b`.
- `CriticalTrees/LocallyFinite/Atoms.lean` from `BGW/LocallyFinite/Atoms.lean`, source SHA-256 `cc451f07da9d30abbc546dd522c7d7678de97884eb122220f3f61d9c105638e2`.
- `CriticalTrees/LocallyFinite/Basic.lean` from `BGW/LocallyFinite/Basic.lean`, source SHA-256 `93891d3643f6ae58d030ead39a1588207876b4175b95eb79fc6632481106ee7a`.
- `CriticalTrees/LocallyFinite/Branching.lean` from `BGW/LocallyFinite/Branching.lean`, source SHA-256 `0544135f5065b53a55fd6a427ecf9e09ac6109dbf6c8b1b8a3c54f445dc9fa4a`.
- `CriticalTrees/LocallyFinite/BridgeLaw.lean` from `BGW/LocallyFinite/BridgeLaw.lean`, source SHA-256 `492fd520143fa2b254828f227f5cb3bf3e603ee0816f3f996b5fbcf4611c96c2`.
- `CriticalTrees/LocallyFinite/Extinction.lean` from `BGW/LocallyFinite/Extinction.lean`, source SHA-256 `aae0ac5b4b464453a931f2380cb04f781718a298b1f5f7c0a252004c94637464`.
- `CriticalTrees/LocallyFinite/ForestWalkLaw.lean` from `BGW/LocallyFinite/ForestWalkLaw.lean`, source SHA-256 `d9940dd8bf9a5403209caba91d797510d6337b29554f962ac8fb22db479e7d05`.
- `CriticalTrees/LocallyFinite/Generation.lean` from `BGW/LocallyFinite/Generation.lean`, source SHA-256 `7fe539b4c25fc08a7bdeb2c22cffa4f864ee43ea9236eb0fae20529158af8b5e`.
- `CriticalTrees/LocallyFinite/GenerationField.lean` from `BGW/LocallyFinite/GenerationField.lean`, source SHA-256 `7872de78c1cfe8e27c497e64fed50e1bffac4d3e37f1fda30076b0a0de7c3c2a`.
- `CriticalTrees/LocallyFinite/GenerationLaw.lean` from `BGW/LocallyFinite/GenerationLaw.lean`, source SHA-256 `ad2b01e136be9114dc106a5221775d381b2c89c244709f71eba79907b5e93053`.
- `CriticalTrees/LocallyFinite/GenerationProcess.lean` from `BGW/LocallyFinite/GenerationProcess.lean`, source SHA-256 `f17dd86ce959d8b22d3373a9ea4f2c3d52d15c445560a157b7ac79b3b7ca2271`.
- `CriticalTrees/LocallyFinite/Groups.lean` from `BGW/LocallyFinite/Groups.lean`, source SHA-256 `4a2d3cf8fb02bf5f6e3751c630a0d75929a94801ba09e94d1e96a63be8d420b6`.
- `CriticalTrees/LocallyFinite/Law.lean` from `BGW/LocallyFinite/Law.lean`, source SHA-256 `ad61deb614f61138f134948cd035f08167a80d9867abdc92edb8ea14957664e4`.
- `CriticalTrees/LocallyFinite/Normalization.lean` from `BGW/LocallyFinite/Normalization.lean`, source SHA-256 `61f1c53a54870913bb4ccaae05724982d16d26e9479f25ba9759c418eb98c407`.
- `CriticalTrees/LocallyFinite/Prune.lean` from `BGW/LocallyFinite/Prune.lean`, source SHA-256 `ce060933dc6c3ecb880878ec18912d28ff998f04c559770ee29ddb618a88326b`.
- `CriticalTrees/LocallyFinite/SizeConditioning.lean` from `BGW/LocallyFinite/SizeConditioning.lean`, source SHA-256 `4b24cfa32992de44fc86762ead9f7550f67ba40fe7870ece0e20b67c03463bb0`.
- `CriticalTrees/LocallyFinite/Topology.lean` from `BGW/LocallyFinite/Topology.lean`, source SHA-256 `f10371fd6889d6b93271f012c84d99a9be99b8e9aa459eea240471d207cdde97`.
- `CriticalTrees/LocallyFinite/WalkLaw.lean` from `BGW/LocallyFinite/WalkLaw.lean`, source SHA-256 `e9a9749b61742c4941825843d479be0efed910155eb8a825a3f005596cd52f4e`.
- `CriticalTrees/Tree/CycleLemma.lean` from `BGW/Tree/CycleLemma.lean`, source SHA-256 `546fb81742bf86da683142518076f4e2bbf88aa06f25f7b94bd638158dcc560d`.
- `CriticalTrees/Tree/Decode.lean` from `BGW/Tree/Decode.lean`, source SHA-256 `1c20ee969087ea9224f3f67ebc507b3ce363d325a965c0f02eb3754053833edb`.
- `CriticalTrees/Tree/Excursion.lean` from `BGW/Tree/Excursion.lean`, source SHA-256 `78370386e7833add77d9573c1585f5968fe0708033b891518d5e4ce7e5e8cb0f`.
- `CriticalTrees/Tree/ForestCycle.lean` from `BGW/Tree/ForestCycle.lean`, source SHA-256 `3295a774730d7af51c7ec5a483713fc272ca454733d0f80bd9628345650623ff`.
- `CriticalTrees/Tree/LocallyFinite.lean` from `BGW/Tree/LocallyFinite.lean`, source SHA-256 `44f694b5f3bfd0eb93143697fd0096995c6c382a0bc226687659490ad59e54c8`.
- `CriticalTrees/Tree/WalkWeight.lean` from `BGW/Tree/WalkWeight.lean`, source SHA-256 `c9c66c4e7b37de4a79b254f9b2ab6e7d677591edc9e1a7e52979db20d5e708cf`.
- `CriticalTrees/Tree/Weight.lean` from `BGW/Tree/Weight.lean`, source SHA-256 `0735e60cac70f43923d65f30b5d4fedcd5695b6839e4b2e827e803dd9b72f9bf`.

## Forest probability proof patterns

`CriticalTrees/Probability/ForestMax.lean` adapts scalar and finite-product proof
patterns from the Apache-2.0 `arXiv-2503.07530v2` development maintained by Igor
Kortchemski. The source license is identical to the preserved Apache-2.0 text.

- `SubcriticalCauchy/ForestBounds.lean`, SHA-256 `9be3c13dd8e51958f9ae3f0ebd455de1127937c98069e761882392c6427967f6`.
- `SubcriticalCauchy/BienaymeForestHeight.lean`, SHA-256 `f8537c6129ed85c84453a0b3487520f6591ee254799d82cf25a84fb7e541df93`.

- `CriticalTrees/LocallyFinite/ExcursionLaw.lean` from `BGW/LocallyFinite/ExcursionLaw.lean`, source SHA-256 `5d5707499b7f1848d6cd88cc051bbbfae1dc95e31519a01b3943d1ca67931f7d`.

## Finite-variance local-limit proof closure

- `CriticalTrees/StableTrees/CriticalSupport.lean` from `BGW/StableTrees/CriticalSupport.lean`, source SHA-256 `e25c9c917283d5490189b78eba634eb554b8f7e7d141114291bddf17204ac33f`.
- `CriticalTrees/StableTrees/Defs.lean` from `BGW/StableTrees/Defs.lean`, source SHA-256 `03a7e01829ecd03c305f6c60c815d0aa9b7ea27be29278a0380ea22e9ffb68a5`.
- `CriticalTrees/StableTrees/RegularVariation/Consequences.lean` from `BGW/StableTrees/RegularVariation/Consequences.lean`, source SHA-256 `4e9cec6861cd5bf49f535f55717e6fa2e9a1775164b01d7a9a1a1715a95cd571`.
- `CriticalTrees/StableTrees/RegularVariation/Defs.lean` from `BGW/StableTrees/RegularVariation/Defs.lean`, source SHA-256 `c0a2c82ccd1594ac68a1f3a2324b6034bfb493c74c5c6ef92d2ea2e7cbd961b3`.
- `CriticalTrees/StableTrees/RegularVariation/Potter.lean` from `BGW/StableTrees/RegularVariation/Potter.lean`, source SHA-256 `c9373873df79619ef6fe0e5cb8d990d95431699d48333e8cda35b8d2a77d75f0`.
- `CriticalTrees/StableTrees/Scalar/Analytic.lean` from `BGW/StableTrees/Scalar/Analytic.lean`, source SHA-256 `6a17a8ff6c563044b02c63a35931b197976be8f73827c1a2615a7c92460bf728`.
- `CriticalTrees/StableTrees/Scalar/CFBounds.lean` from `BGW/StableTrees/Scalar/CFBounds.lean`, source SHA-256 `2a3e79899c07f8d7385279d6f1575b0f6865125dd2fc1eac74b382941f26e5fd`.
- `CriticalTrees/StableTrees/Scalar/Convergence.lean` from `BGW/StableTrees/Scalar/Convergence.lean`, source SHA-256 `1627227c6fada742f0d99708cdbd392081c50c5b2d4003e8211683e147107071`.
- `CriticalTrees/StableTrees/Scalar/Density.lean` from `BGW/StableTrees/Scalar/Density.lean`, source SHA-256 `94c19bbd424164d454a86197b8d1a1da45fc46db9e23714cff7ba9b545b3e604`.
- `CriticalTrees/StableTrees/Scalar/FiniteVariance.lean` from `BGW/StableTrees/Scalar/FiniteVariance.lean`, source SHA-256 `f682945b72ec3ad7690ec4eab301ac6144487317da87e499844315d38936c17e`.
- `CriticalTrees/StableTrees/Scalar/Lattice.lean` from `BGW/StableTrees/Scalar/Lattice.lean`, source SHA-256 `5ce407ff33ec578d41e3a6fd68e0cbcd680172a84e874db64a1b31fde96676d3`.
- `CriticalTrees/StableTrees/Scalar/LimitLaw.lean` from `BGW/StableTrees/Scalar/LimitLaw.lean`, source SHA-256 `abb7a8d2fed1226492efad2b9783b3c2f9c41e73470d23a74726c11cb037b685`.
- `CriticalTrees/StableTrees/Scalar/LocalLimit.lean` from `BGW/StableTrees/Scalar/LocalLimit.lean`, source SHA-256 `33fb981fb3b6bfc3892c4566b6a163a58e39a89f54836d6733a88500eaad4fc9`.
- `CriticalTrees/StableTrees/Scalar/Normalization.lean` from `BGW/StableTrees/Scalar/Normalization.lean`, source SHA-256 `2a9605a852aebd2e24f151adc02b9c886212fadda91743b8405c0fd2bb6c1989`.
- `CriticalTrees/StableTrees/Scalar/WalkCF.lean` from `BGW/StableTrees/Scalar/WalkCF.lean`, source SHA-256 `7232d1a3370999b3be6fa84e5fb7c13192ba3c9a2194d7ee571ca8f43ba73d1e`.

- `CriticalTrees/StableTrees/Scalar/WalkVector.lean` from `BGW/StableTrees/Scalar/WalkVector.lean`, source SHA-256 `8e6fa6a8c3e7092c019fea5310cdcd15a47dfd5f0fec9bf142ee4cb72b089c04`.

The large-time lattice lower-bound argument in
`CriticalTrees/Universal/FiniteVarianceBridge.lean` is adapted from
`BGW/StableTrees/Scalar/ForestBounds.lean`, source SHA-256
`02c0ecac1004f24de6cbed92fecd29e35003db0c826d480c447b85a723c29894`.
The original Apache-2.0 license is preserved in the license file identified above.
