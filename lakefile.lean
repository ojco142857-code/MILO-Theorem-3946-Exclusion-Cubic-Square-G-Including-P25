import Lake
open Lake DSL

package teorema_3946_nog where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3946NoG where
  roots := #[`Teorema3946NoG]

lean_lib Teorema3946NoGVerificado where
  roots := #[`Teorema3946NoGVerificado]
