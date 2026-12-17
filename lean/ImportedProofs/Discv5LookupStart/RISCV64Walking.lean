import ImportedProofs.Discv5LookupStart.RISCV64Opening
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

theorem empty_rule (o : Start p base l i book d code initial) (bound : n < NodeFind.slotCount)
    (miss : (i.nodes n).marker ≠ 1)
    (w : Inv p base l i book d code initial (.scan k n) s)
    (guard : Guard p base initial s) (grant : ByteRead p (put s .nextPC (fallPC base 45)) ((memberArea l n).base+104)) :
    Total (Step c) (Audit c) (.body (.member n)) s (Inv p base l i book d code initial (.next k n)) := by
  obtain ⟨h,data,prior⟩ := w
  change n < 442 at bound
  rw [nodesPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_marker o h (data.table.flags n bound) guard grant
  change (i.nodes n).marker ≠ 1#8 at miss
  have pick : markerTarget (i.nodes n).marker = 52 := by
    simp [markerTarget,markerJump,miss]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data.skip miss,prior⟩

theorem member_rule (o : Start p base l i book d code initial) (bound : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (w : Inv p base l i book d code initial (.scan k n) s)
    (guard : Guard p base initial s) (grant : ByteRead p (put s .nextPC (fallPC base 45)) ((memberArea l n).base+104)) :
    Total (Step c) (Audit c) (.body (.member n)) s (Inv p base l i book d code initial (.insert k n)) := by
  obtain ⟨h,data,prior⟩ := w
  change n < 442 at bound
  rw [nodesPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_marker o h (data.table.flags n bound) guard grant
  change (i.nodes n).marker = 1#8 at hit
  have pick : markerTarget (i.nodes n).marker = 48 := by
    simp [markerTarget,markerJump,hit]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data,prior⟩

theorem step_rule (o : Start p base l i book d code initial) (bound : n < NodeFind.slotCount)
    (w : Inv p base l i book d code initial (.next k n) s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv p base l i book d code initial (.scan k (n+1))) := by
  obtain ⟨h,data,prior⟩ := w
  obtain ⟨path,pins,same⟩ := step_next o bound h guard
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data,prior⟩
end Discv5.LookupStart.RISCV64
