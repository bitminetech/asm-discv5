import ImportedProofs.Secp256k1Sign.RecordBytesARM64
import ImportedProofs.Secp256k1Sign.RecordTable
import Proofs.Discv5RLPBytesEthLib

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.RLPBytes.ARM64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {s t : State} {xs0 : List UInt8}

structure EncodedField (xs0 : List UInt8) (s t : State) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 51 + 5 * (length s).toNat
  memory : t.mem = s.mem.writeBytes (output s).base (field xs0)
  cursor : t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (field xs0).length
  restored : t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  safe : ∀ ev ∈ trace, Granted s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.cells addr = s.mem.cells addr

theorem encode_field (grant : Entry s)
    (input : dataBytes s = xs0.map UInt8.toBitVec) (fits : xs0.length < 2^64) :
    ∃ u trace, EncodedField xs0 s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.ARM64.discv5_rlp_bytes.equal.termination s grant
  obtain ⟨wire,equal,mem,cursor⟩ := _root_.ARM64.discv5_rlp_bytes.equal.reference s u trace grant run
  rw [input, RLPBytes.ethlib_equivalent _ (by simpa using fits)] at equal
  cases equal
  have access := _root_.ARM64.discv5_rlp_bytes.equal.memorySafety s u trace grant run
  exact ⟨u, trace, run, bound, mem, cursor, _root_.ARM64.discv5_rlp_bytes.equal.abi s u trace grant run,
    access.1, access.2⟩

theorem field_trace {u v : State} {xs ys : List Access}
    (one : Entry s) (two : Entry t) (same : SamePublic s t)
    (left : EncodedField xs0 s u xs)
    (right : EncodedField xs0 t v ys) : xs = ys :=
  _root_.ARM64.discv5_rlp_bytes.equal.publicTrace s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.ARM64
