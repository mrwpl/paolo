import Lake
open Lake DSL

package negativity where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

require Stacks from git
  "https://github.com/AxiomMath/Stacks" @ "5ed82d14634e8d9576bb844c7bd4e3da66d450e7"

lean_lib Negativity where
