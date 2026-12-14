import ImportedProofs.Discv5RLPDecode.Supplier
import ImportedProofs.Discv5RLPDecode.X86ABI
import ImportedProofs.Discv5RLPDecode.RISCV64

open Discv5.RLPDecode

example : Rlp.Baseline.Equal Rlp.ARM64.target .decode := Rlp.ARM64.rlp_decode.equal
example : Rlp.Baseline.Equal Rlp.X86_64.target .decode := Rlp.X86_64.rlp_decode.equal
example : Rlp.Baseline.Equal Rlp.RISCV64.target .decode := Rlp.RISCV64.rlp_decode.equal

example : Equal Rlp.ARM64.target := arm64Supplier
example : Equal Discv5.RLPDecode.X86.target := Discv5.RLPDecode.X86.equal
example {i p a s m layout ordinary} :
    RISCV64User.Callable (i := i) (p := p) (a := a) (s := s)
      (m := m) (layout := layout) (ordinary := ordinary) :=
  RISCV64User.rlp_decode_equal
