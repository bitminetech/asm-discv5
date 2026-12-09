import Proofs.Discv5IPFitsRISCV64ExitSafety

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

def InputReadGranted (p : Placement) (s : Machine) (event : Access) : Prop :=
  (∀ a w, event.read = some (a, w) → ∀ i < w,
    InputData p s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)) ∧ event.write = none

theorem input_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index : Index) (a : Address) (w : Nat)
    (read : (callerEvent base index a).read = some (a, w))
    (write : (callerEvent base index a).write = none)
    (loan : ∀ i < w, InputData p s (a + BitVec.ofNat 64 i)) :
    InputReadGranted p s (callerEvent base index a) := by
  refine ⟨?_, write⟩
  intro b size actual
  have eq : some (a, w) = some (b, size) := read.symm.trans actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  intro i fit
  have allowed := loan i fit
  exact ⟨allowed, entry.platform.readGrant _ (.inl allowed)⟩

theorem context_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    InputReadGranted p s (callerEvent base 18 (context s)) := by
  apply input_event entry 18 (context s) 8 rfl rfl
  intro i fit
  exact .inl (context_span entry i fit)

theorem policy_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index : Index) (off : Nat) (fits : off + 8 ≤ 40)
    (read : (callerEvent base index ((policyLoan p s).base + BitVec.ofNat 64 off)).read =
      some ((policyLoan p s).base + BitVec.ofNat 64 off, 8))
    (write : (callerEvent base index ((policyLoan p s).base + BitVec.ofNat 64 off)).write = none) :
    InputReadGranted p s (callerEvent base index ((policyLoan p s).base + BitVec.ofNat 64 off)) := by
  apply input_event entry index _ 8 read write
  intro i fit
  exact .inr (.inr (.inl (policy_span entry off fits i fit)))

theorem candidate_family_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index : Index) (read : (callerEvent base index (candidateBase s + 8#64)).read = some (candidateBase s + 8#64, 8))
    (write : (callerEvent base index (candidateBase s + 8#64)).write = none) :
    InputReadGranted p s (callerEvent base index (candidateBase s + 8#64)) := by
  apply input_event entry index _ 8 read write
  intro i fit
  exact .inr (.inl (candidate_family_span entry i fit))

theorem slot_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index : Index) (slotIndex off width : Nat) (within : slotIndex < slots) (fits : off + width ≤ stride)
    (read : (callerEvent base index (slotBase p s slotIndex + BitVec.ofNat 64 off)).read =
      some (slotBase p s slotIndex + BitVec.ofNat 64 off, width))
    (write : (callerEvent base index (slotBase p s slotIndex + BitVec.ofNat 64 off)).write = none) :
    InputReadGranted p s (callerEvent base index (slotBase p s slotIndex + BitVec.ofNat 64 off)) :=
  input_event entry index _ width read write (slot_input entry slotIndex off width within fits)

end Discv5.IPFits.RISCV64

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem fixed_policy_events {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    InputReadGranted p s (callerEvent base 22 ((policyLoan p s).base + 0#64)) ∧
    InputReadGranted p s (callerEvent base 26 ((policyLoan p s).base + 8#64)) ∧
    InputReadGranted p s (callerEvent base 32 ((policyLoan p s).base + 32#64)) ∧
    InputReadGranted p s (callerEvent base 41 ((policyLoan p s).base + 16#64)) ∧
    InputReadGranted p s (callerEvent base 47 ((policyLoan p s).base + 24#64)) ∧
    InputReadGranted p s (callerEvent base 68 ((policyLoan p s).base + 32#64)) ∧
    InputReadGranted p s (callerEvent base 84 ((policyLoan p s).base + 8#64)) ∧
    InputReadGranted p s (callerEvent base 90 ((policyLoan p s).base + 0#64)) := by
  exact ⟨policy_event entry 22 0 (by decide) rfl rfl,
    policy_event entry 26 8 (by decide) rfl rfl,
    policy_event entry 32 32 (by decide) rfl rfl,
    policy_event entry 41 16 (by decide) rfl rfl,
    policy_event entry 47 24 (by decide) rfl rfl,
    policy_event entry 68 32 (by decide) rfl rfl,
    policy_event entry 84 8 (by decide) rfl rfl,
    policy_event entry 90 0 (by decide) rfl rfl⟩

theorem fixed_candidate_events {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    InputReadGranted p s (callerEvent base 37 (candidateBase s + 8#64)) ∧
    InputReadGranted p s (callerEvent base 58 (candidateBase s + 8#64)) := by
  exact ⟨candidate_family_event entry 37 rfl rfl, candidate_family_event entry 58 rfl rfl⟩

theorem fixed_slot_events {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (within : i < slots) :
    InputReadGranted p s (callerEvent base 54 (slotBase p s i + 104#64)) ∧
    InputReadGranted p s (callerEvent base 57 (slotBase p s i + 80#64)) ∧
    InputReadGranted p s (callerEvent base 74 (slotBase p s i + 105#64)) := by
  exact ⟨slot_event entry 54 i 104 1 within (by decide) rfl rfl,
    slot_event entry 57 i 80 8 within (by decide) rfl rfl,
    slot_event entry 74 i 105 1 within (by decide) rfl rfl⟩

end Discv5.IPFits.RISCV64
