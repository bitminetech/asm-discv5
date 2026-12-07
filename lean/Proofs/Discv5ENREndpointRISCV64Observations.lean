import Proofs.Discv5ENREndpointRISCV64Contract

namespace Discv5.ENREndpoint.RISCV64

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)

theorem writeEvents_frame {place : Placement} {s current : Machine} (entry : Entry place s)
    {events : List Footprint} (grant : ∀ e ∈ events, WriteGranted (destination s) e.write)
    (a : Address) (outside : ¬Owned place (destination s) a) :
    (writeEvents place current events).mem[a.toNat]? = current.mem[a.toNat]? := by
  induction events generalizing current with
  | nil => rfl
  | cons e es ih =>
    have remaining : ∀ other ∈ es, WriteGranted (destination s) other.write :=
      fun other listed => grant other (List.mem_cons_of_mem _ listed)
    have next := effectFrame (s := current) entry.boundary e.write
      (grant e (List.mem_cons_self ..)) a outside
    exact (ih remaining (current := storeEffect place current e.write)).trans next

private theorem observed_store (p : Address) (a b : RecordFields) (i : Slot) :
    (storeAt p a i).map (fun w => (w.virtual, w.width)) =
      (storeAt p b i).map (fun w => (w.virtual, w.width)) := by
  unfold storeAt
  split <;> rfl

theorem public_trace_exact {left right : Placement} {a b : Machine} (pub : PublicEq a b left right) :
    programTrace left a = programTrace right b := by
  have routeEq : route (fields left.mapping (source a)) = route (fields right.mapping (source b)) := by
    unfold route tail6 portTail
    rw [pub.layout4, pub.layout6, pub.specific6, pub.inherit4]
    by_cases v4 : (fields left.mapping (source a)).port4 = 0#64
    · have w4 := pub.nonzero4.mp v4
      by_cases v6 : (fields left.mapping (source a)).port6 = 0#64
      · simp only [if_pos v4, if_pos w4, if_pos v6, if_pos (pub.nonzero6.mp v6)]
      · simp only [if_pos v4, if_pos w4, if_neg v6, if_neg (fun h => v6 (pub.nonzero6.mpr h))]
    · have w4 : (fields right.mapping (source b)).port4 ≠ 0#64 := fun h => v4 (pub.nonzero4.mpr h)
      by_cases v6 : (fields left.mapping (source a)).port6 = 0#64
      · simp only [if_neg v4, if_neg w4, if_pos v6, if_pos (pub.nonzero6.mp v6)]
      · simp only [if_neg v4, if_neg w4, if_neg v6, if_neg (fun h => v6 (pub.nonzero6.mpr h))]
  simp only [programTrace, programEvents, footprints, List.map_map, routeEq]
  apply List.map_congr_left
  intro i _
  unfold Function.comp observationAt
  simp only [pub.pc, pub.inputAddress, pub.outputAddress, observed_store (destination b)
    (fields left.mapping (source b)) (fields right.mapping (source b)) i]

end Discv5.ENREndpoint.RISCV64
