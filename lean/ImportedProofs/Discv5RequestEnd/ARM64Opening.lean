import ImportedProofs.Discv5RequestEnd.ARM64Audit
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem enter_rule (o : Start l i book d code initial) (access : AccessAtStart initial l i) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i book d code initial .dispatch) := by
  obtain ⟨path,rest⟩ := boot_run o access
  exact local_step path (by intro h; cases h) rest

theorem checking_rule (o : Start l i book d code initial) (purpose : i.purpose = 2)
    (w : Inv l i book d code initial .dispatch s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .dispatch) s (Inv l i book d code initial .find) := by
  obtain ⟨h,arg,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_checkPeer o h arg guard
  have pick : checkPeerTarget i.purpose = 14 := by
    rw [purpose]; rfl
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,purpose,data,prior⟩

theorem other_rule (o : Start l i book d code initial) (purpose : i.purpose ≠ 2)
    (w : Inv l i book d code initial .dispatch s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .dispatch) s (Inv l i book d code initial .lookup) := by
  obtain ⟨h,arg,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_checkPeer o h arg guard
  have pick : checkPeerTarget i.purpose = 38 := by
    change i.purpose ≠ 2#8 at purpose
    simp [checkPeerTarget,checkPeerJump,purpose]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,reg,purpose,data,prior⟩

theorem ignore_rule (o : Start l i book d code initial) (purpose : i.purpose ≠ 1)
    (w : Inv l i book d code initial .lookup s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .lookup) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,arg,other,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_lookup o h arg guard
  have pick : lookupTarget i.purpose = 64 := by
    change i.purpose ≠ 1#8 at purpose
    simp [lookupTarget,lookupJump,purpose]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  rw [reference,follow,if_neg other,if_neg (fun pair => purpose pair.1)]
  exact ⟨pins,.direct prior⟩

theorem lookup_rule (o : Start l i book d code initial) (purpose : i.purpose = 1)
    (w : Inv l i book d code initial .lookup s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .lookup) s (Inv l i book d code initial .locate) := by
  obtain ⟨h,arg,other,data,prior⟩ := w
  obtain ⟨path,pins,reg,same⟩ := test_lookup o h arg guard
  have pick : lookupTarget i.purpose = 40 := by
    rw [purpose]; rfl
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,purpose,data,prior⟩

theorem removed_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial .removed s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .removed) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨path,pins⟩ := removal_end o h guard
  exact local_step path (by intro h; cases h) ⟨pins,out⟩

theorem leave_rule (o : Start l i book d code initial) (w : Inv l i book d code initial .leave s)
    (guard : Guard initial s)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i book d code initial .done) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨t,path,same,ret,_⟩ := leave o h guard read
  apply local_step path (fun _ => by rw [same])
  simp only [Inv,same]
  exact ⟨ret,out,h.text o⟩
end Discv5.RequestEnd.ARM64
