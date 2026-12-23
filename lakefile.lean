import Lake
open Lake DSL

package unifiedRamseySeries where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib UnifiedRamseySeries where
  srcDir := "lean"
  roots := #[
    `InfiniteC4Books,
    `C4OddBooks,
    `C4RegularParity,
    `UniversalRamsey,
    `ParametricBookUniform,
    `ClassicalCopyLifts,
    `PentagonDeletion,
    `Gap6ClosureOdd,
    `Gap6ClosureOddV2,
    `C4Paper1MasterSynthesis,
    `C4Q11DeepObstructions,
    `BookPaper2MasterSynthesis,
    `BookWitnessChecker,
    `OddGap6Exact41And49,
    `ClassicalR5_26AndPaper3Synthesis
  ]
