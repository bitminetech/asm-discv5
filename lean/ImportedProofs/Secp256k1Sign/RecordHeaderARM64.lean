import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPHeaderARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.RLPHeader.ARM64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {s t : State} {len : BitVec 64}

structure EncodedHeader (len : BitVec 64) (s t : State) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 45
  memory : t.mem = s.mem.writeBytes (output s).base (RLPHeader.reference len 0xc0#64)
  cursor : t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (RLPHeader.reference len 0xc0#64).length
  restored : t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  safe : ∀ ev ∈ trace, Granted s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.cells addr = s.mem.cells addr

theorem encode_header (grant : Entry s)
    (size : length s = len) (kind : tag s = 0xc0#64) :
    ∃ u trace, EncodedHeader len s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.ARM64.discv5_rlp_header.equal.termination s grant
  have encoded := _root_.ARM64.discv5_rlp_header.equal.reference s u trace grant run
  dsimp only at encoded
  rw [size,kind,RLPHeader.ethlibReference_eq _ _ (.inr rfl)] at encoded
  have access := _root_.ARM64.discv5_rlp_header.equal.memorySafety s u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.ARM64.discv5_rlp_header.equal.abi s u trace grant run,
    access.1, access.2⟩

theorem header_trace {u v : State} {xs ys : List Access}
    (one : Entry s) (two : Entry t) (same : SamePublic s t)
    (left : EncodedHeader len s u xs)
    (right : EncodedHeader len t v ys) : xs = ys :=
  _root_.ARM64.discv5_rlp_header.equal.publicTrace s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.ARM64
