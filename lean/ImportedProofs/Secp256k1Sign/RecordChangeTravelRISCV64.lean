import ImportedProofs.Secp256k1Sign.RecordChangeSetterFrameRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeStackRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

open Discv5.Baseline (Address)


open Discv5.RecordBuild.RISCV64 (statePtr)

variable {initial s v : CPU} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {keep : Address → Prop}

theorem Progress.route {ep : Bool}
    (h : Progress initial.pc ep s v x req sk (stateAt initial.mem (rootPtr initial))
      (window s.mem.read8 (tmpPtr initial)))
    (start : AfterSave initial s x req sk)
    (frame : Retained keep s.mem.read8 v.mem.read8)
    (saved : covers keep (tmpPtr initial) 1544)
    (off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr initial + 104 + BitVec.ofNat 64 j.val) :
    let t := afterSetter ep v
    let u := signingCall initial.pc t
    ((full x req.writes = false ∧ Dock initial.pc t u ∧
      Retained keep s.mem.read8 u.mem.read8 ∧
      BuildStart x req sk (stateAt initial.mem (rootPtr initial))
        (window u.mem.read8 (u.reg 19)) u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = initial.pc + 138 ∧
      Retained keep s.mem.read8 t.mem.read8 ∧
      Rejection x req sk (stateAt initial.mem (rootPtr initial))
        (window t.mem.read8 (t.reg 19)) (window t.mem.read8 (t.reg 18)))) := by
  let t := afterSetter ep v
  let u := signingCall initial.pc t
  obtain ⟨sp,mem,ptr,branch⟩ := h
  have root : t.reg 18 = rootPtr initial := ptr.root.trans start.regs.2.2.2.1
  have backup : t.reg 19 = tmpPtr initial := ptr.tmp.trans start.regs.2.2.2.2
  have hold : Retained keep s.mem.read8 t.mem.read8 := by
    show Retained keep _ (afterSetter ep v).mem.read8
    rw [mem];exact frame
  rcases branch with ⟨room,pc,dock,data⟩ | ⟨full,pc,reject⟩
  · have retained : Retained keep s.mem.read8 u.mem.read8 := by
      obtain ⟨ip,_,_⟩ := adjust_effect true t
      have nextPC : (RecordBuild.RISCV64.execute (adjust true) t).pc = initial.pc + 112 := by
        rw [ip,pc,BitVec.add_assoc];rfl
      obtain ⟨_,_,_,_,memory⟩ := enter_build _ _ nextPC
      unfold u signingCall
      rw [memory]
      exact hold.trans (adjust_retains true t (by rw [root];exact off))
    refine .inl ⟨room,dock,retained,data.seq,?_,data.room,data.staged,data.input⟩
    have journal : u.reg 19 = tmpPtr initial := dock.backup.trans backup
    rw [journal]
    exact retained.snapshot saved data.backup
  · refine .inr ⟨full,pc,hold,reject.move (fun _ _ => rfl) ?_⟩
    rw [backup]
    exact fun i hi => hold _ (saved i hi)

end Discv5.RecordChange.RISCV64
