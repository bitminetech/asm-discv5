import ImportedProofs.Secp256k1Sign.RecordBytesX86_64
import ImportedProofs.Secp256k1Sign.RecordTable
import Proofs.Discv5RLPBytesEthLib

namespace Discv5.RecordBuild.X86_64
open X86
open Discv5.RLPBytes.X86_64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {a : Authority} {s t : Cpu} {xs0 : List UInt8}

structure EncodedField (a : Authority) (xs0 : List UInt8) (s t : Cpu) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 76 + (length s).toNat
  memory : t.mem = writeBytes s.mem (output s).base (field xs0)
  cursor : t.regs.rax = (output s).base + BitVec.ofNat 64 (field xs0).length
  restored : t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ protectedState s = protectedState t
  safe : ∀ ev ∈ trace, Granted a s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.read addr = s.mem.read addr

theorem encode_field (grant : Entry a s)
    (input : dataBytes s = xs0.map UInt8.toBitVec) (fits : xs0.length < 2^64) :
    ∃ u trace, EncodedField a xs0 s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.X86_64.discv5_rlp_bytes.equal.termination a s grant
  obtain ⟨wire,equal,mem,cursor⟩ := _root_.X86_64.discv5_rlp_bytes.equal.reference a s u trace grant run
  rw [input, RLPBytes.ethlib_equivalent _ (by simpa using fits)] at equal
  cases equal
  have access := _root_.X86_64.discv5_rlp_bytes.equal.memorySafety a s u trace grant run
  exact ⟨u, trace, run, bound, mem, cursor, _root_.X86_64.discv5_rlp_bytes.equal.abi a s u trace grant run,
    access.1, access.2⟩

theorem field_trace {b : Authority} {u v : Cpu} {xs ys : List Access}
    (one : Entry a s) (two : Entry b t) (same : SamePublic s t)
    (left : EncodedField a xs0 s u xs)
    (right : EncodedField b xs0 t v ys) : xs = ys :=
  _root_.X86_64.discv5_rlp_bytes.equal.publicTrace a b s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.X86_64
