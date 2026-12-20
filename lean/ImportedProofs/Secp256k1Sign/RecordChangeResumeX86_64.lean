import ImportedProofs.Secp256k1Sign.RecordChangeInvariant
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSuccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeUndoX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

theorem Rejoined.branch {a : NestedBuild l base (Change.next x req.writes)} {e : a.Environment}
    {tick v tr xs}
    (h : Rejoined (req := req) parent s a before saved capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (room : full x req.writes = false)
    (target : canonical (parent - BitVec.ofNat 64 (distance .emit)) = true)
    (failPC : canonical (parent + 128) = true)
    (apart : ∀ i < 2096, 8 ≤ (s.regs.rbp + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat) :
    let q := (execute RecordBuild.X86_64.leave v)
    (route x req a.key = .published ∧
      let t := toEmit (step (jumpStatus true) (step checkStatus q))
      t.rip = parent - BitVec.ofNat 64 (distance .emit) ∧
      t.mem.readSize .q t.regs.rsp = parent + 126 ∧
      t.regs.rdi = q.regs.r15 ∧ t.regs.rsp = q.regs.rsp - 8 ∧ t.ms = none ∧
      t.mem = q.mem.writeSize .q (q.regs.rsp - 8) (parent + 126) ∧
      Resume before saved x req.writes a.key capacity used (stateAt (byteView t.mem) q.regs.rbp) 0) ∨
    (route x req a.key = .failed ∧
      let t := unbuild q
      t.rip = parent + 132 ∧ t.ms = none ∧ t.regs = q.regs ∧
      Rejection x req a.key before saved (stateAt (byteView t.mem) t.regs.rbp)) := by
  rcases Resume.branch (req := req) h.resumed ordered valid room h.status with ⟨done,ok⟩ | ⟨failed,bad⟩
  · exact .inl ⟨done,successful_build (req := req) h.pc h.platform.1 ok target failPC
      (by rw [h.root,h.stack];exact apart) h.resumed⟩
  · exact .inr ⟨failed,failed_build (req := req) h.pc h.platform.1 bad failPC h.resumed⟩

end Discv5.RecordChange.X86_64
