import ImportedProofs.Secp256k1LiftX.ARM64.ComputePowerPath
import ImportedProofs.Secp256k1LiftX.ARM64.RootPath

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.ARM64 (stack destination)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure SquareReady (initial before after : State) (x : Nat) : Prop where
  resources : FieldResources initial after
  pc : after.pc = initial.pc + 0xfc#64
  live : after.status = .Running
  parity : after.readReg64 .x21 = before.readReg64 .x21
  square : (LimbSlot.scratch.contents initial after).value =
    multiply (encodeMont prime (rootCandidate x)) (encodeMont prime (rootCandidate x))
  rhs : (LimbSlot.radicand.contents initial after).value = encodeMont prime (Discv5.Imported.Secp256k1LiftX.rhs x)
  candidate : (LimbSlot.candidate.contents initial after).value = encodeMont prime (rootCandidate x)
  frame : ∀ p, ¬ (LimbSlot.scratch.region initial).Contains p → after.mem.cells p = before.mem.cells p

theorem square_path_exact {initial beforePower before : State} {x : Nat}
    (state : CandidateReady initial beforePower before x)
    (rhsBefore : (LimbSlot.radicand.contents initial beforePower).value = encodeMont prime (rhs x))
    (powerState : PowerGeometry initial (powerEntry beforePower))
    (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem) :
    LinkedExecution (images initial.pc) before (Call.squareY.fieldEvents .mul before)
        (Call.squareY.fieldReturned .mul before) ∧
      (Call.squareY.fieldEvents .mul before).length ≤ 256 ∧
      SquareReady initial before (Call.squareY.fieldReturned .mul before) x := by
  have reduced : (LimbSlot.candidate.contents initial before).value < prime := by
    rw [state.candidate]
    exact Nat.mod_lt _ prime_pos
  let after := Call.squareY.fieldReturned .mul before
  obtain ⟨run, cost, effect⟩ := state.fields.execute_site_exact .squareY .mul rfl state.pc
    (loaded .lift) (loaded (.arithmetic .mul)) state.live reduced reduced
  have frameValid := state.fields.frame.toReadable.valid
  have rhsOutside : (LimbSlot.scratch.region initial).Disjoint (LimbSlot.radicand.region initial) :=
    fun p h => regionSlices_disjoint _ 192 32 256 32 frameValid (by decide)
      (by change _ ≤ 448; decide) p ⟨h.2, h.1⟩
  have yOutside : (LimbSlot.scratch.region initial).Disjoint (LimbSlot.candidate.region initial) :=
    fun p h => regionSlices_disjoint _ 224 32 256 32 frameValid (by decide)
      (by change _ ≤ 448; decide) p ⟨h.2, h.1⟩
  have rhsUnchanged : LimbSlot.radicand.contents initial before = LimbSlot.radicand.contents initial beforePower := by
    have kept (p : Word) (inside : (LimbSlot.radicand.region initial).Contains p) :
        before.mem.cells p = beforePower.mem.cells p := by
      apply state.shared p (.inr (.inl (regionSlice_inside _ 192 32 frameValid
        (by change _ ≤ 448; decide) p inside)))
      · intro hit
        exact regionSlices_disjoint _ 0 160 192 32 frameValid (by decide)
          (by change _ ≤ 448; decide) p ⟨powerState.work ▸ hit, inside⟩
      · intro hit
        exact regionSlices_disjoint _ 192 32 224 32 frameValid (by decide)
          (by change _ ≤ 448; decide) p ⟨inside, powerState.result ▸ hit⟩
    have same := Crypto.P256.PointLoad.read_limbs_on (LimbSlot.radicand.valid state.fields)
      kept 0 (by change 0 + 32 ≤ 32; decide)
    simpa only [LimbSlot.contents, BitVec.add_zero] using same
  refine ⟨run, cost, ⟨effect.resource, effect.pc, effect.live, effect.parity,
    ?_, ?_, ?_, effect.frame⟩⟩
  · have value := effect.number
    change (LimbSlot.scratch.contents initial after).value =
      multiply (LimbSlot.candidate.contents initial before).value
        (LimbSlot.candidate.contents initial before).value at value
    simpa only [state.candidate] using value
  · rw [effect.contents_kept .radicand rhsOutside, rhsUnchanged, rhsBefore]
  · rw [effect.contents_kept .candidate yOutside, state.candidate]

theorem square_path {initial beforePower before : State} {x : Nat}
    (state : CandidateReady initial beforePower before x)
    (rhsBefore : (LimbSlot.radicand.contents initial beforePower).value = encodeMont prime (rhs x))
    (powerState : PowerGeometry initial (powerEntry beforePower))
    (loaded : ∀ routine, (images initial.pc routine).CodeLoaded before.mem) :
    ∃ events after, LinkedExecution (images initial.pc) before events after ∧
      events.length ≤ 256 ∧ SquareReady initial before after x := by
  obtain ⟨run, cost, result⟩ := square_path_exact state rhsBefore powerState loaded
  exact ⟨_, _, run, cost, result⟩

theorem SquareReady.test {initial before after : State} {x : Nat}
    (square : SquareReady initial before after x)
    (loaded : (image initial.pc).CodeLoaded after.mem) :
    RootChecked initial.pc after ∧ (matchingSquare after ↔ rootCandidate x ^ 2 % prime = Discv5.Imported.Secp256k1LiftX.rhs x) := by
  have sp := square.resources.registers.stack
  have lhsAddress : (LimbSlot.scratch.region initial).base = after.sp + 96#64 := by
    rw [sp]
    change initial.sp - 448#64 + 256#64 = initial.sp - 288#64 + 96#64
    bv_omega
  have rhsAddress : (LimbSlot.radicand.region initial).base = after.sp + 32#64 := by
    rw [sp]
    change initial.sp - 448#64 + 192#64 = initial.sp - 288#64 + 32#64
    bv_omega
  have lhs := square.resources.readSlot .scratch
  have r := square.resources.readSlot .radicand
  rw [lhsAddress] at lhs
  rw [rhsAddress] at r
  refine ⟨root_checked square.pc loaded square.live lhs r, ?_⟩
  apply square_matches_reference after x
  · rw [← lhsAddress]
    exact square.square
  · rw [← rhsAddress]
    exact square.rhs

end Discv5.Imported.Secp256k1LiftX.ARM64
