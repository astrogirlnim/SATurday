# Third-party notices

## Noemesis (Kamil Braun)

Parts of this repository are derived from Kamil Braun's project.

- Work title: Noemesis: A Framework for Autonomous Mathematical Research
- Author: Kamil Braun
- Source: https://github.com/kbr-/math-research (copy consulted at commit `8904bf09a5376f48a00d1c25d079bf0c6441502a`)
- Related paper identifier cited in our files: arXiv 2609.23015
- Licenses: MIT for software; Creative Commons Attribution 4.0 International (CC BY 4.0) for research writing, exposition and documentation

The material derived from it is the Lean development of the bit pigeonhole lower bound for DAG-like resolution over parities, taken from `formalization/claims/` and `formalization/third-party-claims/` of that project.

### Derived files

The files below were ported and modified from that development. They are adapted to this repository's namespaces and modules, and some proofs differ, but many lines of code are taken over unchanged. Each file's module documentation says which source files it follows.

- `theory/Theory/ProofComplexity/BraunAffineFinite.lean`
- `theory/Theory/ProofComplexity/BraunAffineForm.lean`
- `theory/Theory/ProofComplexity/BraunAssembly.lean`
- `theory/Theory/ProofComplexity/BraunAugChessboard.lean`
- `theory/Theory/ProofComplexity/BraunAugComplex.lean`
- `theory/Theory/ProofComplexity/BraunAugCover.lean`
- `theory/Theory/ProofComplexity/BraunBitPHPInitial.lean`
- `theory/Theory/ProofComplexity/BraunBitPHPTransfer.lean`
- `theory/Theory/ProofComplexity/BraunChessboardFilling.lean`
- `theory/Theory/ProofComplexity/BraunClauseCover.lean`
- `theory/Theory/ProofComplexity/BraunClauseRegistry.lean`
- `theory/Theory/ProofComplexity/BraunClauseResolution.lean`
- `theory/Theory/ProofComplexity/BraunClauseWeakening.lean`
- `theory/Theory/ProofComplexity/BraunCommonKernel.lean`
- `theory/Theory/ProofComplexity/BraunCompactDecoder.lean`
- `theory/Theory/ProofComplexity/BraunCompactTransfer.lean`
- `theory/Theory/ProofComplexity/BraunCoordPairs.lean`
- `theory/Theory/ProofComplexity/BraunCubeDrop.lean`
- `theory/Theory/ProofComplexity/BraunCubeResidualDualSeparation.lean`
- `theory/Theory/ProofComplexity/BraunDag.lean`
- `theory/Theory/ProofComplexity/BraunDagRegistry.lean`
- `theory/Theory/ProofComplexity/BraunENS.lean`
- `theory/Theory/ProofComplexity/BraunENSLowRank.lean`
- `theory/Theory/ProofComplexity/BraunENSRemoval.lean`
- `theory/Theory/ProofComplexity/BraunKernelBounds.lean`
- `theory/Theory/ProofComplexity/BraunLiteralProduct.lean`
- `theory/Theory/ProofComplexity/BraunMatchingBase.lean`
- `theory/Theory/ProofComplexity/BraunMatchingFiltration.lean`
- `theory/Theory/ProofComplexity/BraunMatchingMomentCompleteness.lean`
- `theory/Theory/ProofComplexity/BraunMatchingMomentCycles.lean`
- `theory/Theory/ProofComplexity/BraunMatchingMomentExtension.lean`
- `theory/Theory/ProofComplexity/BraunMatchingMomentRelabeling.lean`
- `theory/Theory/ProofComplexity/BraunMatchingNormalForm.lean`
- `theory/Theory/ProofComplexity/BraunMomentChains.lean`
- `theory/Theory/ProofComplexity/BraunPC.lean`
- `theory/Theory/ProofComplexity/BraunPCBoolean.lean`
- `theory/Theory/ProofComplexity/BraunParameterBounds.lean`
- `theory/Theory/ProofComplexity/BraunRestriction.lean`
- `theory/Theory/ProofComplexity/BraunRowCube.lean`
- `theory/Theory/ProofComplexity/BraunRowCubeIsolation.lean`
- `theory/Theory/ProofComplexity/BraunRowLinear.lean`
- `theory/Theory/ProofComplexity/BraunTwoRow.lean`
- `theory/Theory/ProofComplexity/BraunZeroCover.lean`

The chessboard homology files (`BraunAugComplex`, `BraunAugCover`, `BraunAugChessboard`, `BraunMomentChains`, `BraunChessboardFilling`) follow Braun's `third-party-claims/` directory. The mathematics there is from the literature; in particular the chessboard complex connectivity bound is due to A. Björner, L. Lovász, S. T. Vrećica and R. T. Živaljević, "Chessboard complexes and matching complexes", J. London Math. Soc. 49 (1994).

### MIT License (software)

The copyright line and permission notice of the source project, reproduced verbatim:

```
MIT License

Copyright (c) 2026 Kamil Braun

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS
IN THE SOFTWARE.
```

### CC BY 4.0 (documentation and exposition)

A few short docstrings and comments in the files listed above are reproduced from the source. To the extent they count as documentation or proof exposition and not as part of the software, they are by Kamil Braun, *Noemesis: A Framework for Autonomous Mathematical Research*, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Changes were made: they appear in adapted files, alongside our own text. No endorsement by the author is implied.
