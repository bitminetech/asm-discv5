import ImportedProofs.Secp256k1Sign.RecordEntryARM64
import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPUIntARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.RLPUInt.ARM64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {s t : State} {x : Input}

structure EncodedSequence (x : Input) (s t : State) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 45
  memory : t.mem = s.mem.writeBytes (output s).base (prefixBytes x 0)
  cursor : t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (prefixBytes x 0).length
  restored : t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  safe : ∀ ev ∈ trace, Granted s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.cells addr = s.mem.cells addr

theorem encode_sequence (grant : Entry s)
    (seq : length s = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence x s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.ARM64.discv5_rlp_uint.equal.termination s grant
  have encoded := _root_.ARM64.discv5_rlp_uint.equal.reference s u trace grant run
  dsimp only at encoded
  rw [RLPUInt.ethlibReference_eq, seq, ← prefix_zero] at encoded
  have access := _root_.ARM64.discv5_rlp_uint.equal.memorySafety s u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.ARM64.discv5_rlp_uint.equal.abi s u trace grant run,
    access.1, access.2⟩

theorem sequence_trace {u v : State} {xs ys : List Access}
    (one : Entry s) (two : Entry t) (same : SamePublic s t)
    (left : EncodedSequence x s u xs)
    (right : EncodedSequence x t v ys) : xs = ys :=
  _root_.ARM64.discv5_rlp_uint.equal.publicTrace s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.ARM64
