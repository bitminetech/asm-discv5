import ImportedProofs.Discv5LookupStart.RISCV64Audit
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

theorem enter_rule (o : Start p base l i book d code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i book d code initial (.search 0)) := by
  exact local_step o.path (by intro h; cases h) ⟨o.head,o.origin,o.boot_save.same o.space⟩

theorem skip_rule (o : Start p base l i book d code initial) (live : i.active k ≠ 0)
    (w : Inv p base l i book d code initial (.search k.val) s)
    (guard : Guard p base initial s) (grant : WordRead p (put s .nextPC (fallPC base 21)) ((lookupArea l k).base+32)) :
    Total (Step c) (Audit c) (.body (.inspect k.val)) s (Inv p base l i book d code initial (.occupied k)) := by
  obtain ⟨h,before,stable⟩ := w
  rw [lookupPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_active o h (before.flags k) guard grant
  change i.active k ≠ 0#64 at live
  have pick : activeNext (i.active k) = 23 := by simp [activeNext,live]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,before,stable⟩

theorem found_rule (o : Start p base l i book d code initial) (hit : vacant i = some k)
    (w : Inv p base l i book d code initial (.search k.val) s)
    (guard : Guard p base initial s) (grant : WordRead p (put s .nextPC (fallPC base 21)) ((lookupArea l k).base+32)) :
    Total (Step c) (Audit c) (.body (.inspect k.val)) s (Inv p base l i book d code initial (.found k)) := by
  obtain ⟨h,before,stable⟩ := w
  rw [lookupPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_active o h (before.flags k) guard grant
  have flag : i.active k = 0 := (vacant_first hit).1
  change i.active k = 0#64 at flag
  have pick : activeNext (i.active k) = 31 := by simp [activeNext,flag]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins.toPinned,pins.loc⟩,hit,before,stable⟩

theorem advance_rule (o : Start p base l i book d code initial) (w : Inv p base l i book d code initial (.occupied k) s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv p base l i book d code initial (.search (k.val+1))) := by
  obtain ⟨h,before,stable⟩ := w
  obtain ⟨path,pins,same⟩ := advance_next o k.isLt h guard
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,before,stable⟩
end Discv5.LookupStart.RISCV64
