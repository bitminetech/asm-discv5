import ImportedProofs.Discv5LookupStart.ARM64Opening
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem empty_rule (o : Start l i book d code initial) (bound : n < NodeFind.slotCount)
    (miss : (i.nodes n).marker ≠ 1)
    (w : Inv l i book d code initial (.scan k n) s)
    (guard : Guard initial s) (grant : s.mem.canRead ((memberArea l n).base+104) 1 = true) :
    Total (Step c) (Audit c) (.body (.member n)) s (Inv l i book d code initial (.next k n)) := by
  obtain ⟨h,data,prior⟩ := w
  change n < 442 at bound
  rw [nodesPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_marker o h (data.table.flags n bound) guard grant
  change (i.nodes n).marker ≠ 1#8 at miss
  have pick : markerTarget (i.nodes n).marker = 45 := by
    simp [markerTarget,markerJump,miss]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data.skip miss,prior⟩

theorem member_rule (o : Start l i book d code initial) (bound : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (w : Inv l i book d code initial (.scan k n) s)
    (guard : Guard initial s) (grant : s.mem.canRead ((memberArea l n).base+104) 1 = true) :
    Total (Step c) (Audit c) (.body (.member n)) s (Inv l i book d code initial (.insert k n)) := by
  obtain ⟨h,data,prior⟩ := w
  change n < 442 at bound
  rw [nodesPC,if_neg (by omega)] at h
  obtain ⟨path,pins,same⟩ := read_marker o h (data.table.flags n bound) guard grant
  change (i.nodes n).marker = 1#8 at hit
  have pick : markerTarget (i.nodes n).marker = 41 := by
    simp [markerTarget,markerJump,hit]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data,prior⟩

theorem step_rule (o : Start l i book d code initial) (bound : n < NodeFind.slotCount)
    (w : Inv l i book d code initial (.next k n) s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .step) s (Inv l i book d code initial (.scan k (n+1))) := by
  obtain ⟨h,data,prior⟩ := w
  obtain ⟨path,pins,same⟩ := step_next o bound h guard
  apply local_step path (by intro h; cases h)
  simp only [Inv,InScan,same]
  exact ⟨pins,data,prior⟩
end Discv5.LookupStart.ARM64
