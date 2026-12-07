import Proofs.Discv5ShellEndpointLinuxRISCV64Contract

namespace Discv5.ShellEndpoint.LinuxRISCV64

set_option linter.unusedSimpArgs false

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

private theorem observed_store (p : Address) (a b : Sockaddr) (i : Slot) :
    (storeAt p a i).map (fun w => (w.virtual, w.width)) =
      (storeAt p b i).map (fun w => (w.virtual, w.width)) := by
  unfold storeAt
  split <;> rfl

theorem public_trace_exact {left right : Placement} {a b : Machine} (pub : PublicEq a b left right) :
    programTrace left a = programTrace right b := by
  have routeEq : route (fields left.mapping (source a)) = route (fields right.mapping (source b)) := by
    let x := fields left.mapping (source a)
    let y := fields right.mapping (source b)
    change route x = route y
    by_cases four : x.family = 2#16
    · have rightFour : y.family = 2#16 := pub.ipv4.mp four
      simp only [route, if_pos four, if_pos rightFour]
    have noFour : y.family ≠ 2#16 := fun h => four (pub.ipv4.mpr h)
    by_cases six : x.family = 10#16
    · have rightSix : y.family = 10#16 := pub.ipv6.mp six
      simp only [route, tail6, if_neg four, if_neg noFour, if_pos six, if_pos rightSix]
      have same := pub.prefixMatch six
      change zeroPrefix x = zeroPrefix y at same
      by_cases z : zeroPrefix x = true
      · have rightZero : zeroPrefix y = true := same.symm.trans z
        have bothTags : (x.ipv6High.extractLsb' 16 16 = 65535#16) ↔
            (y.ipv6High.extractLsb' 16 16 = 65535#16) := pub.mappingTag six z
        simp only [if_pos z, if_pos rightZero, propext bothTags]
      · simp only [if_neg z, if_neg (fun h => z (same.trans h))]
    · have noSix : y.family ≠ 10#16 := fun h => six (pub.ipv6.mpr h)
      simp only [route, if_neg four, if_neg noFour, if_neg six, if_neg noSix]
  simp only [programTrace, programEvents, footprints, List.map_map, routeEq]
  apply List.map_congr_left
  intro i _
  unfold Function.comp observationAt
  simp only [pub.pc, pub.inputAddress, pub.outputAddress, observed_store (destination b)
    (fields left.mapping (source b)) (fields right.mapping (source b)) i]

end Discv5.ShellEndpoint.LinuxRISCV64
