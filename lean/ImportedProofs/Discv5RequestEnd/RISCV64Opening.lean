import ImportedProofs.Discv5RequestEnd.RISCV64Audit
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

theorem enter_rule (o : Start p base l i book d code initial) (access : AccessAtStart p base initial l i) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i book d code initial .dispatch) := by
  obtain ⟨path,rest⟩ := boot_run o access
  exact local_step path (by intro h; cases h) rest

theorem checking_rule (o : Start p base l i book d code initial) (purpose : i.purpose = 2)
    (w : Inv p base l i book d code initial .dispatch s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .dispatch) s (Inv p base l i book d code initial .find) := by
  obtain ⟨h,arg,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_checkPeer o h arg guard
  have pick : checkPeerTarget i.purpose = 21 := by
    rw [purpose]; rfl
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,purpose,data,prior⟩

theorem other_rule (o : Start p base l i book d code initial) (purpose : i.purpose ≠ 2)
    (w : Inv p base l i book d code initial .dispatch s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .dispatch) s (Inv p base l i book d code initial .lookup) := by
  obtain ⟨h,arg,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_checkPeer o h arg guard
  have pick : checkPeerTarget i.purpose = 45 := by
    change i.purpose ≠ 2#8 at purpose
    simp [checkPeerTarget,checkPeerJump,purpose]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,reg,purpose,data,prior⟩

theorem ignore_rule (o : Start p base l i book d code initial) (purpose : i.purpose ≠ 1)
    (w : Inv p base l i book d code initial .lookup s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .lookup) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨h,arg,other,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_lookup o h arg guard
  have pick : lookupTarget i.purpose = 68 := by
    change i.purpose ≠ 1#8 at purpose
    simp [lookupTarget,lookupJump,purpose]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  rw [reference,follow,if_neg other,if_neg (fun pair => purpose pair.1)]
  exact ⟨pins,.direct prior⟩

theorem lookup_rule (o : Start p base l i book d code initial) (purpose : i.purpose = 1)
    (w : Inv p base l i book d code initial .lookup s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .lookup) s (Inv p base l i book d code initial .locate) := by
  obtain ⟨h,arg,other,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_lookup o h arg guard
  have pick : lookupTarget i.purpose = 47 := by
    rw [purpose]; rfl
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,purpose,data,prior⟩

theorem removed_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial .removed s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .removed) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨path,pins⟩ := removal_end o h guard
  exact local_step path (by intro h; cases h) ⟨pins,out⟩

theorem leave_rule (o : Start p base l i book d code initial) (w : Inv p base l i book d code initial .leave s)
    (platform : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i book d code initial .done) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨t,path,same,ret,_⟩ := leave o h platform
  apply local_step path (fun _ => by unfold ramView view; rw [same])
  simp only [Inv,show ramView p t = ramView p s by unfold ramView view; rw [same]]
  exact ⟨ret,out,h.text o⟩
end Discv5.RequestEnd.RISCV64
