import ImportedProofs.Discv5LookupStart.X86_64Audit
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem enter_rule (o : Start l i book d code initial) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i book d code initial (.search 0)) := by
  exact local_step o.path (by intro h; cases h) ⟨o.head,o.origin,o.boot_save.same o.space⟩

theorem skip_rule (o : Start l i book d code initial) (live : i.active k ≠ 0)
    (w : Inv l i book d code initial (.search k.val) s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.inspect k.val)) s (Inv l i book d code initial (.occupied k)) := by
  obtain ⟨h,before,stable⟩ := w
  rw [lookupPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_active o h (before.flags k) guard
  change i.active k ≠ 0#64 at live
  have pick : activeNext (i.active k) = 14 := by simp [activeNext,live]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,before,stable⟩

theorem found_rule (o : Start l i book d code initial) (hit : vacant i = some k)
    (w : Inv l i book d code initial (.search k.val) s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.inspect k.val)) s (Inv l i book d code initial (.found k)) := by
  obtain ⟨h,before,stable⟩ := w
  rw [lookupPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_active o h (before.flags k) guard
  have flag : i.active k = 0 := (vacant_first hit).1
  change i.active k = 0#64 at flag
  have pick : activeNext (i.active k) = 22 := by simp [activeNext,flag]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins.toPinned,pins.loc⟩,hit,before,stable⟩

theorem advance_rule (o : Start l i book d code initial) (w : Inv l i book d code initial (.occupied k) s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .advance) s (Inv l i book d code initial (.search (k.val+1))) := by
  obtain ⟨h,before,stable⟩ := w
  obtain ⟨path,pins,same⟩ := advance_next o k.isLt h guard
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,before,stable⟩
end Discv5.LookupStart.X86_64
