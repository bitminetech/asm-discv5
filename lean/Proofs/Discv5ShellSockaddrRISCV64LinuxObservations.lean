import Proofs.Discv5ShellSockaddrRISCV64LinuxContract

namespace Discv5.ShellSockaddr.RISCV64.Linux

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

private theorem observed_store (p : Address) (a b : Fields) (i : Slot) :
    (storeAt p a i).map (fun w => (w.virtual, w.width)) =
      (storeAt p b i).map (fun w => (w.virtual, w.width)) := by
  unfold storeAt
  split <;> rfl

theorem public_trace_exact {left right : Placement} {a b : Machine} (pub : PublicEq a b left right) :
    programTrace left a = programTrace right b := by
  have routeEq : route (socketFamily a) (fields left.mapping (source a)).family =
      route (socketFamily b) (fields right.mapping (source b)).family := by
    rw [pub.family, pub.tag]
  simp only [programTrace, programEvents, footprints, List.map_map, routeEq]
  apply List.map_congr_left
  intro i _
  unfold Function.comp observationAt
  simp only [pub.pc, pub.inputAddress, pub.outputAddress, observed_store (destination b)
    (fields left.mapping (source b)) (fields right.mapping (source b)) i]

end Discv5.ShellSockaddr.RISCV64.Linux
