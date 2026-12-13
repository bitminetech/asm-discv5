import ImportedProofs.Secp256k1PointAdd.ARM64.Locals

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

def contiguous : List (Stage × Nat) → Nat → Nat → Prop
  | [], current, finish => current = finish
  | (_, site) :: rest, current, finish => site = current + 16 ∧ contiguous rest (site + 4) finish

def bodySteps (stages : List (Stage × Nat)) : Nat :=
  (stages.map fun (stage, _) => 5 + childSteps stage.operation).sum

theorem exact_order : sites.map Prod.fst = stages := rfl

theorem complete_body : contiguous sites 188 848 := by
  repeat' first | apply And.intro | rfl

theorem body_count : bodySteps sites = 3649 := by decide +kernel

theorem slot_in_locals {s : Arm64.State} (valid : (stack s).Valid) (slot : Slot) (p : Word) :
    (slotRegion s slot).Contains p → (localsRegion s).Contains p := by
  have localValid : (localsRegion s).Valid :=
    regionSlice_valid _ 0 448 valid (by change 448 ≤ 544; decide)
  have h := regionSlice_inside (localsRegion s) slot.offset 32 localValid (slot_fit slot) p
  simpa [localsRegion, slotRegion, regionSlice] using h

inductive BodyWalk {base : Word} (inv : Invocation base) :
    List (Stage × Nat) → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) : BodyWalk inv [] s [] s
  | cons {stage : Stage} {offset : Nat} {rest : List (Stage × Nat)}
      {s out : Arm64.State} {following : List InstructionObservation}
      (site : Site stage offset)
      (before : BodyState inv s (base + BitVec.ofNat 64 (offset - 16)))
      (effect : ChildEffect stage.operation (called stage offset s) (stageRun stage offset s))
      (tail : BodyWalk inv rest (stageRun stage offset s) following out) :
      BodyWalk inv ((stage, offset) :: rest) s (stageEvents stage offset s ++ following) out

theorem run_body {base : Word} (inv : Invocation base) (plan : List (Stage × Nat))
    {s : Arm64.State} {current finish : Nat} {map output : SlotMap}
    (included : ∀ i ∈ plan, i ∈ sites)
    (next : contiguous plan current finish)
    (state : BodyState inv s (base + BitVec.ofNat 64 current))
    (view : LocalView inv.cpu s.mem map)
    (result : runPlan map (plan.map Prod.fst) = some output) :
    ∃ out events, LinkedExecution (images base) s events out ∧ events.length = bodySteps plan ∧
      BodyState inv out (base + BitVec.ofNat 64 finish) ∧ LocalView inv.cpu out.mem output ∧
      (∀ p, ¬ (localsRegion inv.cpu).Contains p → out.mem.cells p = s.mem.cells p) ∧
      BodyWalk inv plan s events out := by
  induction plan generalizing s current map with
  | nil =>
    change current = finish at next
    subst finish
    change some map = some output at result
    have eq := Option.some.inj result
    subst output
    exact ⟨s, [], .nil s state.live, rfl, state, view, (fun _ _ => rfl), .nil s⟩
  | cons site rest ih =>
    obtain ⟨stage, offset⟩ := site
    obtain ⟨eq, linked⟩ := next
    have checked := site_checked stage offset (included _ (by simp))
    have sitePC : offset - 16 = current := by omega
    cases mapStep : applyMap map stage with
    | none => simp [runPlan, mapStep] at result
    | some mapNext =>
      have remainder : runPlan mapNext (rest.map Prod.fst) = some output := by
        simpa [runPlan, List.foldlM, mapStep] using result
      have atStage := sitePC.symm ▸ state
      obtain ⟨path, length, midway, interim, memory, effect⟩ :=
        body_stage inv checked atStage view mapStep
      obtain ⟨out, following, tail, tailLength, final, values, frame, walk⟩ :=
        ih (fun i hi => included i (by simp [hi])) linked midway interim remainder
      refine ⟨out, _, path.append tail, ?_, final, values, ?_, .cons checked atStage effect walk⟩
      · simp [List.length_append, length, tailLength, bodySteps]
      · intro p outside
        exact (frame p outside).trans (memory p (fun hp => outside (slot_in_locals inv.stackValid _ _ hp)))

end Discv5.Imported.Secp256k1PointAdd.ARM64
