import ImportedProofs.Discv5RequestEnd.ARM64Opening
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

theorem missing_rule (o : Start l i book d code initial) (miss : peer i = none)
    (w : Inv l i book d code initial .check s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .check) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,arg,purpose,⟨r,data⟩,prior⟩ := w
  have value : nodeResult i = 0#64 := by
    rw [nodeResult,miss]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_node_findResult o h arg guard
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  unfold peer at miss
  simp only [reference,follow,purpose,if_true,miss,Option.map_none,Option.getD_none]
  exact ⟨pins,.direct prior⟩

theorem present_rule (o : Start l i book d code initial) (hit : peer i = some n)
    (w : Inv l i book d code initial .check s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .check) s (Inv l i book d code initial (.capture n)) := by
  obtain ⟨h,arg,purpose,⟨r,data⟩,prior⟩ := w
  have value : nodeResult i = peerBase i n := by
    rw [nodeResult,hit]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_node_findResult o h arg guard
  have nz : peerBase i n ≠ 0#64 := node_nonzero o.space.valid data.layout.nodes hit
  have pick : node_findResultTarget (peerBase i n) = 18 := by simp [node_findResultTarget,nz]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,reg,purpose,hit,⟨r,data⟩,prior⟩

theorem idle_rule (o : Start l i book d code initial) (idle : i.lookup.active = 0)
    (w : Inv l i book d code initial .locate s)
    (guard : Guard initial s)
    (access : LookupAccess initial s l i) :
    Total (Step c) (Audit c) (.body .locate) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,purpose,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,same⟩ := inspect_run o h data purpose guard access
  have pick : activeNext i.lookup.active = 64 := by
    rw [idle]; rfl
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  have other : i.purpose ≠ 2 := by rw [purpose]; decide
  rw [reference,follow,if_neg other,if_neg (fun pair => pair.2 idle)]
  exact ⟨pins.toPinned,.direct prior⟩

theorem locate_rule (o : Start l i book d code initial) (active : i.lookup.active ≠ 0)
    (w : Inv l i book d code initial .locate s)
    (guard : Guard initial s)
    (access : LookupAccess initial s l i) :
    Total (Step c) (Audit c) (.body .locate) s (Inv l i book d code initial .search) := by
  obtain ⟨h,purpose,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,same⟩ := inspect_run o h data purpose guard access
  have pick : activeNext i.lookup.active = 52 := by
    change i.lookup.active ≠ 0#64 at active
    simp [activeNext,active]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,purpose,active,⟨r,data⟩,prior⟩

end Discv5.RequestEnd.ARM64
