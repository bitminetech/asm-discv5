import ImportedProofs.Secp256k1Sign.RecordChangeSetterFrameX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeStackX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

open Crypto.HMACSHA256.X86_64 (savedBase)

open Discv5.RecordBuild.X86_64 (statePtr)

variable {initial s v : Cpu} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {keep : Address → Prop}

theorem Progress.route {ep : Bool}
    (h : Progress initial.rip ep s v x req sk (stateAt (byteView initial.mem) (rootPtr initial))
      (window s.mem.read (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read v.mem.read)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → 8 ≤ (q - (rootPtr initial + 104)).toNat)
    (push : ∀ q, keep q → 8 ≤ (q - (initial.regs.rsp - 56 - 8)).toNat) :
    let t := afterSetter ep v
    let u := signingCall t
    ((full x req.writes = false ∧ Dock initial.rip t u ∧
      Retained keep s.mem.read u.mem.read ∧
      BuildStart x req sk (stateAt (byteView initial.mem) (rootPtr initial))
        (window u.mem.read (u.regs.r12)) (byteView u.mem) (statePtr u)) ∨
     (full x req.writes = true ∧ t.rip = initial.rip + 132 ∧
      Retained keep s.mem.read t.mem.read ∧
      Rejection x req sk (stateAt (byteView initial.mem) (rootPtr initial))
        (window t.mem.read (t.regs.r12)) (window t.mem.read (t.regs.rbp)))) := by
  let t := afterSetter ep v
  let u := signingCall t
  obtain ⟨sp,mem,ptr,running,branch⟩ := h
  have root : t.regs.rbp = rootPtr initial := ptr.root.trans start.regs.2.2.2.2.1
  have backup : t.regs.r12 = tmpPtr initial := ptr.tmp.trans start.regs.2.2.2.2.2
  have hold : Retained keep s.mem.read t.mem.read := by
    show Retained keep _ (afterSetter ep v).mem.read
    rw [mem];exact frame
  rcases branch with ⟨room,pc,target,dock,data⟩ | ⟨full,pc,reject⟩
  · have retained : Retained keep s.mem.read u.mem.read := by
      have nextPC : (step (adjust true) t).rip = initial.rip + 105 := by
        rw [adjust_effect true t running]
        change t.rip + 4 = _
        rw [pc,BitVec.add_assoc];rfl
      have ok : (step (adjust true) t).ms = none := by rw [adjust_effect true t running];exact running
      have regs : (step (adjust true) t).regs = t.regs := by rw [adjust_effect true t running];rfl
      obtain ⟨_,_,_,_,_,memory⟩ := enter_build _ _ nextPC ok target
      unfold u signingCall
      rw [memory,regs]
      have higher : t.regs.rsp = initial.regs.rsp - 56 := sp.trans start.stack
      refine (hold.trans (adjust_retains true t running (by rw [root];exact off))).trans ?_
      intro q hq
      exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (by rw [higher];exact push q hq)
    refine .inl ⟨room,dock,retained,data.seq,?_,data.room,data.staged,data.input⟩
    have journal : u.regs.r12 = tmpPtr initial := dock.backup.trans backup
    rw [journal]
    exact retained.snapshot saved data.backup
  · refine .inr ⟨full,pc,hold,reject.move (fun _ _ => rfl) ?_⟩
    rw [backup]
    exact fun i hi => hold _ (saved i hi)

end Discv5.RecordChange.X86_64
