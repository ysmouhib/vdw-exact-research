import Lake
open Lake DSL

package vdw_certs where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib VdwCerts where
  roots := #[`VdwCerts]
