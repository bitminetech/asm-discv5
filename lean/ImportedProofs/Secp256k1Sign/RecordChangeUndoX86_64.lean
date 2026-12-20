import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBuildX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : Cpu} {base : Val}


attribute [local irreducible] step

def unbuild (s : Cpu) := step (adjust false) (step (jumpStatus true) (step checkStatus s))

theorem failed_build (pc : s.rip = base + 113) (live : s.ms = none) (bad : s.regs.rax ≠ 0)
    (target : canonical (base + 128) = true)
    (h : Resume before saved x req.writes sk capacity used
      (stateAt (byteView s.mem) s.regs.rbp) s.regs.rax) :
    let t := unbuild s
    t.rip = base + 132 ∧ t.ms = none ∧ t.regs = s.regs ∧
    Rejection x req sk before saved (stateAt (byteView t.mem) t.regs.rbp) := by
  let q := step (jumpStatus true) (step checkStatus s)
  obtain ⟨ip,ok,regs,mem,_⟩ := status_effect s true base live pc target
  have eq : q.rip = base + 128 := by rw [if_neg bad] at ip; exact ip
  have seq : Sequence (stateAt (byteView q.mem) q.regs.rbp) (x.seq+1) := by
    rw [mem,regs]
    exact (h.1 bad).2.1
  have written := adjust_bytes false q ok (x.seq+1) seq
  have post : (step (adjust false) q).regs = q.regs := by rw [adjust_effect false q ok];rfl
  refine ⟨?_,?_,post.trans regs,.build h bad ?_⟩
  · change (step (adjust false) q).rip = _
    rw [adjust_effect false q ok]
    change q.rip + 4 = _
    rw [eq,BitVec.add_assoc];rfl
  · rw [unbuild,adjust_effect false _ ok]
    exact ok
  · unfold unbuild
    rw [post,← mem,← regs]
    exact written

def toRestore (s : Cpu) := step (branch .restore) (execute restoreArgs s)

theorem enter_restore (pc : s.rip = base + 132) (live : s.ms = none)
    (target : canonical (base - BitVec.ofNat 64 (distance .restore)) = true) :
    let t := toRestore s
    t.rip = base - BitVec.ofNat 64 (distance .restore) ∧
    t.mem.readSize .q t.regs.rsp = base + 152 ∧
    t.regs.rdi = s.regs.rbp + 496 ∧ t.regs.rsi = s.regs.r12 ∧ t.regs.rdx = 1544 ∧
    t.regs.rsp = s.regs.rsp - 8 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (base + 152) := by
  obtain ⟨ip,ok,sp,mem,dst,src,len⟩ := restore_args s live
  have siteEq : (execute restoreArgs s).rip = base + BitVec.ofNat 64 (site .restore) := by
    rw [ip,pc,BitVec.add_assoc];rfl
  rw [toRestore,call_effect .restore base _ ok siteEq target]
  refine ⟨rfl,?_,dst,src,len,?_,ok,?_⟩
  · change ((execute restoreArgs s).mem.writeSize .q ((execute restoreArgs s).regs.rsp - 8)
      (base + 152)).readSize .q ((execute restoreArgs s).regs.rsp - 8) = _
    rw [read64_write64]
  · exact congrArg (· - 8) sp
  · change (execute restoreArgs s).mem.writeSize .q ((execute restoreArgs s).regs.rsp - 8)
      (base + 152) = _
    rw [sp,mem]

end Discv5.RecordChange.X86_64
