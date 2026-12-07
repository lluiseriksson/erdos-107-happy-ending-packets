import Lake
open Lake DSL

package erdos107_packets where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Erdos107Packets where
  srcDir := "lean"
