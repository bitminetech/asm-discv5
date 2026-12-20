import ImportedProofs.Secp256k1Sign.RecordEntryX86_64
import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPUIntX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Discv5.RLPUInt.X86_64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {a : Authority} {s t : Cpu} {x : Input}

structure EncodedSequence (a : Authority) (x : Input) (s t : Cpu) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 69
  memory : t.mem = writeBytes s.mem (output s).base (prefixBytes x 0)
  cursor : t.regs.rax = (output s).base + BitVec.ofNat 64 (prefixBytes x 0).length
  restored : t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ protectedState s = protectedState t
  safe : ∀ ev ∈ trace, Granted a s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.read addr = s.mem.read addr

theorem encode_sequence (grant : Entry a s)
    (seq : s.regs.rsi = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence a x s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.X86_64.discv5_rlp_uint.equal.termination a s grant
  have encoded := _root_.X86_64.discv5_rlp_uint.equal.reference a s u trace grant run
  dsimp only at encoded
  rw [RLPUInt.ethlibReference_eq, seq, ← prefix_zero] at encoded
  have access := _root_.X86_64.discv5_rlp_uint.equal.memorySafety a s u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.X86_64.discv5_rlp_uint.equal.abi a s u trace grant run,
    access.1, access.2⟩

theorem sequence_trace {b : Authority} {u v : Cpu} {xs ys : List Access}
    (one : Entry a s) (two : Entry b t) (same : SamePublic s t)
    (left : EncodedSequence a x s u xs)
    (right : EncodedSequence b x t v ys) : xs = ys :=
  _root_.X86_64.discv5_rlp_uint.equal.publicTrace a b s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.X86_64
