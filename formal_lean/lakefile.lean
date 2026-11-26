import Lake
open Lake DSL

package a212334_supercongruence where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib A212334Proof where

lean_exe verify_proofs where
  root := `VerifyProofs
