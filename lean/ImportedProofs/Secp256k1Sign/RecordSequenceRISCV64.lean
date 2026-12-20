import ImportedProofs.Secp256k1Sign.RecordUIntRISCV64
import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPUIntRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Discv5.StoreBE.RISCV64 (Placement outputMemory)
open Discv5.RLPUInt.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {p : Placement} {l : LinkLayout} {s t : Machine} {x : Input}

structure EncodedSequence (p : Placement) (l : LinkLayout) (x : Input) (s t : Machine) (trace : List Access) : Prop where
  run : Completed p (sequenceBase l) s t trace
  bound : trace.length ≤ 74
  memory : t.mem = (outputMemory p s (pointer s) (prefixBytes x 0)).mem
  cursor : t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (prefixBytes x 0).length)
  restored : t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = s.regs.get? .x1 ∧ Kept s t
  safe : ∀ ev ∈ trace, Granted p (sequenceBase l) s ev
  frame : ∀ physical, ¬ OutputBacking p s physical → t.mem[physical]? = s.mem[physical]?

theorem encode_sequence (grant : Entry p s (sequenceBase l))
    (seq : inputValue s = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence p l x s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.RISCV64.discv5_rlp_uint.equal.termination p s (sequenceBase l) grant
  have encoded := _root_.RISCV64.discv5_rlp_uint.equal.reference p s (sequenceBase l) u trace grant run
  dsimp only at encoded
  rw [RLPUInt.ethlibReference_eq, seq, ← prefix_zero] at encoded
  have access := _root_.RISCV64.discv5_rlp_uint.equal.memorySafety p s (sequenceBase l) u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.RISCV64.discv5_rlp_uint.equal.abi p s (sequenceBase l) u trace grant run,
    access.1, access.2.1⟩

theorem sequence_trace {u v : Machine} {xs ys : List Access}
    (one : Entry p s (sequenceBase l)) (two : Entry p t (sequenceBase l)) (same : SamePublic s t)
    (left : EncodedSequence p l x s u xs)
    (right : EncodedSequence p l x t v ys) : xs = ys :=
  _root_.RISCV64.discv5_rlp_uint.equal.publicTrace p (sequenceBase l) s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.RISCV64
