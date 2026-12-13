import ImportedProofs.Secp256k1LiftX.ARM64.DecodeParity

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow (encodeMont)

def selectedY (s : State) : Nat :=
  let positive := encodeMont prime (rootCandidate (originalX s))
  if rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2 then positive else (prime - positive) % prime

structure SignReady (initial before after : State) : Prop where
  fields : FieldResources initial after
  pc : after.pc = initial.pc + 0x188#64
  live : after.status = .Running
  candidate : (LimbSlot.candidate.contents initial after).value = selectedY initial
  kept : ∀ p, ¬ (LimbSlot.zero.region initial).Contains p → ¬ (LimbSlot.candidate.region initial).Contains p →
    after.mem.cells p = before.mem.cells p

def matchingParity (s : State) : Prop :=
  rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2

noncomputable def signState (initial before : State) : State := by
  classical
  exact if matchingParity initial then before
    else Call.negateY.fieldReturned .sub (runDecoded LocalStore.zero.setup before)

noncomputable def signEvents (initial before : State) : List InstructionObservation := by
  classical
  exact if matchingParity initial then [] else
    decodedEvents LocalStore.zero.setup before ++
      Call.negateY.fieldEvents .sub (runDecoded LocalStore.zero.setup before)

structure SignStages (initial before : State) : Prop where
  zeroed : ¬ matchingParity initial →
    LocallyAssigned initial before (runDecoded LocalStore.zero.setup before) .zero
  loaded : ¬ matchingParity initial →
    (images initial.pc (.arithmetic .sub)).CodeLoaded (runDecoded LocalStore.zero.setup before).mem
  negated : ¬ matchingParity initial →
    (Call.negateY.fieldReturned .sub (runDecoded LocalStore.zero.setup before)).status = .Running

theorem correct_sign_exact {s gate before : State} (r : ParityReady s gate before)
    (loaded : ∀ routine, (images s.pc routine).CodeLoaded before.mem) :
    LinkedExecution (images s.pc) before (signEvents s before) (signState s before) ∧
      (signEvents s before).length ≤ 512 ∧ SignReady s before (signState s before) ∧ SignStages s before := by
  by_cases same : matchingParity s
  · simp only [signEvents, signState, if_pos same]
    have branch : rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2 := same
    refine ⟨.nil _ r.live, by decide, ⟨r.fields, ?_, r.live, ?_, fun _ _ _ => rfl⟩,
      ⟨fun no => (no same).elim, fun no => (no same).elim, fun no => (no same).elim⟩⟩
    · rw [r.pc, if_pos branch]
    · rw [selectedY, if_pos branch]
      exact r.candidate
  · simp only [signEvents, signState, if_neg same]
    have branch : ¬ rootCandidate (originalX s) % 2 = (originalTag s).toNat % 2 := same
    have pc : before.pc = s.pc + BitVec.ofNat 64 LocalStore.zero.offset := by
      rw [r.pc, if_neg branch]
      rfl
    let zeroed := runDecoded LocalStore.zero.setup before
    obtain ⟨stores, storeCost, z⟩ := LocalStore.zero.assign_exact r.fields pc (loaded .lift) r.live
    have disjoint : (LimbSlot.zero.region s).Disjoint (LimbSlot.candidate.region s) := fun p hp =>
      regionSlices_disjoint _ 224 32 320 32 r.fields.frame.toReadable.valid (by decide)
        (by change _ ≤ 448; decide) p ⟨hp.2, hp.1⟩
    have positive : (LimbSlot.candidate.contents s zeroed).value = encodeMont prime (rootCandidate (originalX s)) := by
      rw [z.keeps_slot .candidate disjoint, r.candidate]
    have zero : (LimbSlot.zero.contents s zeroed).value = 0 := by
      change (LocalStore.zero.destination.contents s zeroed).value = _
      rw [z.value]
      change (⟨0#64, 0#64, 0#64, 0#64⟩ : Crypto.P256.ModAdd.Words).value = 0
      decide +kernel
    have lhs : (LimbSlot.zero.contents s zeroed).value < prime := by rw [zero]; exact prime_pos
    have rhs : (LimbSlot.candidate.contents s zeroed).value < prime := by
      rw [positive]
      exact Nat.mod_lt _ prime_pos
    let endState := Call.negateY.fieldReturned .sub zeroed
    obtain ⟨operation, subCost, effect⟩ := z.fields.execute_site_exact .negateY .sub rfl z.pc
      (stores.keeps_code (loaded .lift)) (stores.keeps_code (loaded (.arithmetic .sub))) z.live lhs rhs
    refine ⟨stores.append operation, ?_, ⟨effect.resource, effect.pc, effect.live, ?_, ?_⟩,
      ⟨fun _ => z, fun _ => stores.keeps_code (loaded _), fun _ => effect.live⟩⟩
    · simp only [List.length_append]
      omega
    · have result := effect.number
      change (LimbSlot.candidate.contents s endState).value =
        ((LimbSlot.zero.contents s zeroed).value + prime - (LimbSlot.candidate.contents s zeroed).value) % prime at result
      simpa only [zero, positive, Nat.zero_add, selectedY, if_neg branch] using result
    · intro p notZero notY
      exact (effect.frame p notY).trans (z.frame p notZero)

theorem correct_sign {s gate before : State} (r : ParityReady s gate before)
    (loaded : ∀ routine, (images s.pc routine).CodeLoaded before.mem) :
    ∃ events after, LinkedExecution (images s.pc) before events after ∧ events.length ≤ 512 ∧ SignReady s before after := by
  obtain ⟨run, cost, result, _⟩ := correct_sign_exact r loaded
  exact ⟨_, _, run, cost, result⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
