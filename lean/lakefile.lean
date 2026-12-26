import Lake
open Lake DSL

package mathnotes where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib CriticalScaleSquareEnergy where

lean_lib PureKleeneFrege where

@[default_target]
lean_lib QuartileTwoDomination where

@[default_target]
lean_lib ForestCover where

@[default_target]
lean_lib RedBValuationLoad where
