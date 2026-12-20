import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPHeaderRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Discv5.StoreBE.RISCV64 (Placement outputMemory)
open Discv5.RLPHeader.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {p : Placement} {base : BitVec 64} {s t : Machine} {len : BitVec 64}

structure EncodedHeader (p : Placement) (base : BitVec 64) (len : BitVec 64) (s t : Machine) (trace : List Access) : Prop where
  run : Completed p base s t trace
  bound : trace.length ≤ 74
  memory : t.mem = (outputMemory p s (pointer s) (RLPHeader.reference len 0xc0#64)).mem
  cursor : t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (RLPHeader.reference len 0xc0#64).length)
  restored : t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = s.regs.get? .x1 ∧ Kept s t
  safe : ∀ ev ∈ trace, Granted p base s ev
  frame : ∀ physical, ¬ OutputBacking p s physical → t.mem[physical]? = s.mem[physical]?

theorem encode_header (grant : Entry p s base)
    (size : inputValue s = len) (kind : tag s = 0xc0#64) :
    ∃ u trace, EncodedHeader p base len s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.RISCV64.discv5_rlp_header.equal.termination p s base grant
  have encoded := _root_.RISCV64.discv5_rlp_header.equal.reference p s base u trace grant run
  dsimp only at encoded
  rw [size,kind,RLPHeader.ethlibReference_eq _ _ (.inr rfl)] at encoded
  have access := _root_.RISCV64.discv5_rlp_header.equal.memorySafety p s base u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.RISCV64.discv5_rlp_header.equal.abi p s base u trace grant run,
    access.1, access.2.1⟩

theorem header_trace {u v : Machine} {xs ys : List Access}
    (one : Entry p s base) (two : Entry p t base) (same : SamePublic s t)
    (left : EncodedHeader p base len s u xs)
    (right : EncodedHeader p base len t v ys) : xs = ys :=
  _root_.RISCV64.discv5_rlp_header.equal.publicTrace p base s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.RISCV64
