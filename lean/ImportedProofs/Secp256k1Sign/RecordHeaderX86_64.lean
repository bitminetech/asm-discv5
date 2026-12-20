import ImportedProofs.Secp256k1Sign.RecordLoop
import Equal.Discv5RLPHeaderX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Discv5.RLPHeader.X86_64

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {a : Authority} {s t : Cpu} {len : BitVec 64}

structure EncodedHeader (a : Authority) (len : BitVec 64) (s t : Cpu) (trace : List Access) : Prop where
  run : Completed s t trace
  bound : trace.length ≤ 67
  memory : t.mem = writeBytes s.mem (output s).base (RLPHeader.reference len 0xc0#64)
  cursor : t.regs.rax = (output s).base + BitVec.ofNat 64 (RLPHeader.reference len 0xc0#64).length
  restored : t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ protectedState s = protectedState t
  safe : ∀ ev ∈ trace, Granted a s ev
  frame : ∀ addr, ¬ (output s).Contains addr → t.mem.read addr = s.mem.read addr

theorem encode_header (grant : Entry a s)
    (size : s.regs.rsi = len) (kind : s.regs.rdx = 0xc0#64) :
    ∃ u trace, EncodedHeader a len s u trace := by
  obtain ⟨u, trace, run, bound, _⟩ := _root_.X86_64.discv5_rlp_header.equal.termination a s grant
  have encoded := _root_.X86_64.discv5_rlp_header.equal.reference a s u trace grant run
  dsimp only at encoded
  rw [size,kind,RLPHeader.ethlibReference_eq _ _ (.inr rfl)] at encoded
  have access := _root_.X86_64.discv5_rlp_header.equal.memorySafety a s u trace grant run
  exact ⟨u, trace, run, bound, encoded.1, encoded.2, _root_.X86_64.discv5_rlp_header.equal.abi a s u trace grant run,
    access.1, access.2⟩

theorem header_trace {b : Authority} {u v : Cpu} {xs ys : List Access}
    (one : Entry a s) (two : Entry b t) (same : SamePublic s t)
    (left : EncodedHeader a len s u xs)
    (right : EncodedHeader b len t v ys) : xs = ys :=
  _root_.X86_64.discv5_rlp_header.equal.publicTrace a b s t u v xs ys one two same left.run right.run

end Discv5.RecordBuild.X86_64
