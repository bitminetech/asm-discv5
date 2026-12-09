import Proofs.Discv5WakeupRISCV64ActionSaved

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem action_kept {before after : Machine} (kept : Discv5.Action.RISCV64.Kept before after)
    (saved : ∀ i < 13, Discv5.Bucket.RISCV64.savedGpr after i = Discv5.Bucket.RISCV64.savedGpr before i) : Kept before after := by
  refine ⟨?_, kept.tags, kept.effects, kept.cycles, kept.choices⟩
  intro reg fixed
  cases reg <;> simp_all [volatile, Discv5.Action.RISCV64.volatile, Discv5.Bucket.RISCV64.volatile,
    Discv5.Bucket.RISCV64.savedGpr] <;>
    first | exact kept.registers _ (by decide) | first
      | exact saved 3 (by decide) | exact saved 4 (by decide) | exact saved 5 (by decide)
      | exact saved 6 (by decide) | exact saved 7 (by decide) | exact saved 8 (by decide)
      | exact saved 9 (by decide) | exact saved 10 (by decide) | exact saved 12 (by decide)

/-- Restore the caller's frame invariant after the nested action; the physical
coverage premises are discharged from the wrapper's separate loans. -/
theorem action_frame {p : Placement} {initial before after : Machine}
    (frame : Frame p initial before) (kept : Discv5.Action.RISCV64.Kept before after)
    (saved : ∀ i < 13, Discv5.Bucket.RISCV64.savedGpr after i = Discv5.Bucket.RISCV64.savedGpr before i)
    (ram : RAMFrame p.ordinary before after) (result : Discv5.Action.RISCV64.Result p before after)
    (nested : ∀ phys, Discv5.Action.RISCV64.OwnStack p before phys → OwnsPhysical p initial phys)
    (published : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) ≠ none → ∀ phys,
      Discv5.Action.RISCV64.Published p before phys → OwnsPhysical p initial phys) :
    Frame p initial after := by
  refine ⟨⟨frame.stable.1.trans (action_kept kept saved), frame.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  have stackAway : ¬ Discv5.Action.RISCV64.OwnStack p before phys := fun h => outside (nested phys h)
  have same : after.mem[phys.toNat]? = before.mem[phys.toNat]? := by
    unfold Discv5.Action.RISCV64.Result at result
    cases h : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
        (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
        (Discv5.Action.RISCV64.argKind before) with
    | none =>
      rw [h] at result
      exact result.2 _ stackAway
    | some reservation =>
      rw [h] at result
      have outputAway : ¬ Discv5.Action.RISCV64.Published p before phys :=
        fun h' => outside (published (by rw [h]; simp) phys h')
      exact result.2.2.2 _ stackAway outputAway
  exact same.trans (frame.outside phys outside)


theorem nested_covered {p : Placement} {initial before : Machine}
    (sp : Gpr.read before .sp = some (Discv5.Bucket.RISCV64.stack initial).base) :
    ∀ phys, Discv5.Action.RISCV64.OwnStack p before phys → OwnsPhysical p initial phys := by
  intro phys ⟨address, inside, eq⟩
  have pointer : Discv5.Bucket.RISCV64.stackPointer before = (Discv5.Bucket.RISCV64.stack initial).base := by
    unfold Discv5.Bucket.RISCV64.stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]
    rfl
  have same : Discv5.Bucket.RISCV64.stack before = nestedStack initial := by
    change Region.mk (Discv5.Bucket.RISCV64.stackPointer before - 112#64) 112 = _
    rw [pointer]
    rfl
  exact ⟨address, .inr (same ▸ inside), eq⟩

theorem span_contains {region : Region} {start addr : Address} {n : Nat}
    (span : Span region start n) (inside : (Region.mk start n).Contains addr) : region.Contains addr := by
  let i := addr.toNat - start.toNat
  change start.toNat ≤ addr.toNat ∧ addr.toNat < start.toNat + n at inside
  have fit : i < n := by unfold i; omega
  have low : i < 2^64 := by have := addr.isLt; unfold i; omega
  have sum : start.toNat + i = addr.toNat := by unfold i; omega
  have eq : start + BitVec.ofNat 64 i = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low, sum, Nat.mod_eq_of_lt addr.isLt]
  exact eq ▸ span i fit

theorem published_loan {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : Discv5.Action.RISCV64.Entry p actual before base)
    (sameBuffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial)
    (success : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) ≠ none) :
    ∀ phys, Discv5.Action.RISCV64.Published p before phys → ∃ a, (outputLoan p initial).Contains a ∧ p.physical a = phys := by
  have fits : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before := by
    by_cases enough : Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.available p before
    · exact enough
    · have absent : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
        (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
        (Discv5.Action.RISCV64.argKind before) = none := by
        unfold Discv5.Action.reference
        change ¬ Discv5.Action.RISCV64.size before ≤ Discv5.Action.RISCV64.capacity p before -
          Discv5.Action.bufferHeader - Discv5.Action.RISCV64.used p before at enough
        simp [enough]
      exact (success absent).elim
  intro phys ⟨address, published, eq⟩
  have loan : (Discv5.Action.RISCV64.bufferLoan p before).Contains address := by
    rcases published with count | output
    · exact span_contains (Discv5.Action.RISCV64.count_span entry) count
    · exact Discv5.Action.RISCV64.output_owned entry fits address output
  exact ⟨address, sameBuffer ▸ loan, eq⟩


theorem published_covered {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : Discv5.Action.RISCV64.Entry p actual before base)
    (sameBuffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial)
    (success : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) ≠ none) :
    ∀ phys, Discv5.Action.RISCV64.Published p before phys → OwnsPhysical p initial phys := by
  intro phys published
  obtain ⟨a, loan, eq⟩ := published_loan entry sameBuffer success phys published
  exact ⟨a, .inl (.inr loan), eq⟩

theorem action_stack_away {p : Placement} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base)
    (sp : Gpr.read before .sp = some (Discv5.Bucket.RISCV64.stack initial).base) :
    ∀ save : Saved, ∀ i < 8, ¬ Discv5.Action.RISCV64.OwnStack p before
      (p.physical (save.address initial + BitVec.ofNat 64 i)) := by
  have pointer : Discv5.Bucket.RISCV64.stackPointer before = (Discv5.Bucket.RISCV64.stack initial).base := by
    unfold Discv5.Bucket.RISCV64.stackPointer
    change before.regs.get? .x2 = _ at sp
    rw [sp]
    rfl
  have same : Discv5.Bucket.RISCV64.stack before = nestedStack initial := by
    change Region.mk (Discv5.Bucket.RISCV64.stackPointer before - 112#64) 112 = _
    rw [pointer]
    rfl
  intro save i hi ⟨address, owned, eq⟩
  have inStack := (saved_span entry save).1 i hi
  exact entry.platform.nestedStackBlind address (save.address initial + BitVec.ofNat 64 i)
    (same ▸ owned) inStack eq

theorem action_output_away {p : Placement} {actual : Nat} {initial before : Machine} {base callBase : Address}
    (entry : FrameEntry p initial base) (callee : Discv5.Action.RISCV64.Entry p actual before callBase)
    (sameBuffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial)
    (success : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) ≠ none) :
    ∀ save : Saved, ∀ i < 8, ¬ Discv5.Action.RISCV64.Published p before
      (p.physical (save.address initial + BitVec.ofNat 64 i)) := by
  intro save i hi published
  obtain ⟨address, loan, eq⟩ := published_loan callee sameBuffer success _ published
  exact entry.platform.stackBlind address (save.address initial + BitVec.ofNat 64 i)
    (.inr (.inr (.inr loan))) ((saved_span entry save).1 i hi) eq

end Discv5.Wakeup.RISCV64
