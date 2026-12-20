import ImportedProofs.Secp256k1Sign.RecordChangeSetterFrameARM64

import ImportedProofs.Secp256k1Sign.RecordChangeStackARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint


open Discv5.RecordBuild.ARM64 (statePtr)

variable {initial s v : State} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {keep : Address → Prop}

theorem Progress.route {ep : Bool}
    (h : Progress initial.pc ep s v x req sk (stateAt initial.mem (rootPtr initial))
      (window s.mem.read8 (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read8 v.mem.read8)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val) :
    let t := afterSetter ep v
    let u := signingCall t
    ((full x req.writes = false ∧ Dock initial.pc t u ∧
      Retained keep s.mem.read8 u.mem.read8 ∧
      BuildStart x req sk (stateAt initial.mem (rootPtr initial))
        (window u.mem.read8 (u.readReg64 .x21)) u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = initial.pc + 168 ∧
      Retained keep s.mem.read8 t.mem.read8 ∧
      Rejection x req sk (stateAt initial.mem (rootPtr initial))
        (window t.mem.read8 (t.readReg64 .x21)) (window t.mem.read8 (t.readReg64 .x20)))) := by
  let t := afterSetter ep v
  let u := signingCall t
  obtain ⟨sp,mem,ptr,running,branch⟩ := h
  have root : t.readReg64 .x20 = rootPtr initial := ptr.root.trans start.regs.2.2.2.2.1
  have backup : t.readReg64 .x21 = tmpPtr initial := ptr.tmp.trans start.regs.2.2.2.2.2
  have hold : Retained keep s.mem.read8 t.mem.read8 := by
    show Retained keep _ (afterSetter ep v).mem.read8
    rw [mem];exact frame
  rcases branch with ⟨room,pc,read,write,dock,data⟩ | ⟨full,pc,reject⟩
  · have retained : Retained keep s.mem.read8 u.mem.read8 := by
      obtain ⟨ip,_,_,_,_⟩ := adjust_effect true read write
      have nextPC : (Crypto.ARM64.Imported.runDecoded (adjust (op true)) t).pc = initial.pc + 132 := by
        rw [ip,pc,BitVec.add_assoc];rfl
      obtain ⟨_,_,_,_,_,memory⟩ := enter_build _ _ nextPC
      unfold u signingCall
      rw [memory]
      exact hold.trans (adjust_retains true t read write (by rw [root];exact off))
    refine .inl ⟨room,dock,retained,data.seq,?_,data.room,data.staged,data.input⟩
    have journal : u.readReg64 .x21 = tmpPtr initial := dock.backup.trans backup
    rw [journal]
    exact retained.snapshot saved data.backup
  · refine .inr ⟨full,pc,hold,reject.move (fun _ _ => rfl) ?_⟩
    rw [backup]
    exact fun i hi => hold _ (saved i hi)

end Discv5.RecordChange.ARM64
