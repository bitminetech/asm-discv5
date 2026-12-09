import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64NativeTrace

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem granted_write_owned {p : Placement} {s : Machine} {event : Event} {address : Address}
    (safe : EventGranted p s event) (write : EventWrites event address) : (stack s).Contains address := by
  obtain ⟨base, width, i, actual, fit, rfl⟩ := write
  cases event with
  | caller access => exact (safe.2 base width actual i fit).1
  | lan obs => cases actual
  | «prefix» obs => cases actual

theorem granted_touch_owned {p : Placement} {s : Machine} {base address : Address} {event : Event}
    (safe : EventGranted p s event) (fetchSafe : FetchGranted p base event) (touch : EventTouches event address) :
    InputData p s address ∨ (stack s).Contains address ∨ InputCode base address := by
  rcases touch with ⟨fetch, belongs, i, fit, rfl⟩ | ⟨loc, width, i, read, fit, rfl⟩ | write
  · cases event with
    | caller access => exact .inr (.inr (.inl ((fetchSafe fetch belongs i fit).1)))
    | lan obs => exact .inr (.inr (.inr (.inl ((fetchSafe fetch belongs i fit).1))))
    | «prefix» obs => exact .inr (.inr (.inr (.inr ((fetchSafe fetch belongs i fit).1))))
  · cases event with
    | caller access => exact (safe.1 loc width read i fit).1.elim Or.inl (fun stack => .inr (.inl stack))
    | lan obs => exact .inl ((safe loc width read i fit).1)
    | «prefix» obs =>
      cases h : obs.data with
      | none => simp [eventRead, h] at read
      | some a =>
        simp [eventRead, h] at read
        obtain ⟨rfl, rfl⟩ := read.symm
        have zero : i = 0 := by omega
        subst i
        simpa using Or.inl (b := (stack s).Contains a ∨ InputCode base a) (safe a h).1
  · exact .inr (.inl (granted_write_owned safe write))

theorem granted_no_physical_conflict {p q : Placement} {a b : Machine} {baseA baseB : Address}
    {ea eb : Event} (separate : SeparatePhysical p q a b baseA baseB)
    (sa : EventGranted p a ea) (fa : FetchGranted p baseA ea)
    (sb : EventGranted q b eb) (fb : FetchGranted q baseB eb) :
    (∀ x y, EventWrites ea x → EventTouches eb y → p.physical x ≠ q.physical y) ∧
    (∀ x y, EventWrites eb x → EventTouches ea y → q.physical x ≠ p.physical y) := by
  constructor
  · intro x y write touch
    exact separate.1 x y (granted_write_owned sa write) (granted_touch_owned sb fb touch)
  · intro x y write touch
    exact separate.2 x y (granted_write_owned sb write) (granted_touch_owned sa fa touch)

theorem native_prefixes_no_physical_conflict {p q : Placement} {a b au bu : Machine} {baseA baseB : Address} {n m : Nat}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (separate : SeparatePhysical p q a b baseA baseB)
    (ra : NativeRun (returnPC a) a n au) (rb : NativeRun (returnPC b) b m bu) :
    ∃ ta tb, TracedRun baseA (returnPC a) a ta au ∧ TracedRun baseB (returnPC b) b tb bu ∧
      ∀ x ∈ ta, ∀ y ∈ tb,
        (∀ i j, EventWrites x i → EventTouches y j → p.physical i ≠ q.physical j) ∧
        (∀ i j, EventWrites y i → EventTouches x j → q.physical i ≠ p.physical j) := by
  obtain ⟨ta, _, tracedA, safeA⟩ := native_prefix_complete_grants ea ra
  obtain ⟨tb, _, tracedB, safeB⟩ := native_prefix_complete_grants eb rb
  refine ⟨ta, tb, tracedA, tracedB, ?_⟩
  intro x xa y yb
  obtain ⟨sa, fa, _⟩ := safeA x xa
  obtain ⟨sb, fb, _⟩ := safeB y yb
  exact granted_no_physical_conflict separate sa fa sb fb

end Discv5.IPFits.RISCV64
