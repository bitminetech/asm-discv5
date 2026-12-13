import ImportedProofs.Secp256k1PointAdd.RISCV64.Stage

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op execute observations)
open ARM64 (SlotMap runPlan)

def threads (current stop : Nat) : List (Stage × Nat) → Bool
  | [] => current == stop
  | (_, offset) :: tail => (current == offset - 8) && threads (offset + 4) stop tail

theorem stage_order : stageSites.map Prod.fst = stages := rfl

theorem complete_sites : threads bodyStart bodyEnd stageSites = true := by decide +kernel

def stageCost (sites : List (Stage × Nat)) : Nat :=
  (sites.map (fun (stage, _) => 5 + childSteps stage.operation)).sum

theorem body_cost : stageCost stageSites = 6870 := by decide +kernel

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [observations, List.length_cons, ih]

theorem stage_trace_length (stage : Stage) (offset : Nat) (s : CPU) :
    (stageTrace stage offset s).length = 5 + childSteps stage.operation := by
  simp only [stageTrace, List.length_append, observations_length, child_length]
  rfl

def runSites (sites : List (Stage × Nat)) (s : CPU) : CPU :=
  sites.foldl (fun t (stage, offset) => stageRun stage offset t) s

def siteTrace : List (Stage × Nat) → CPU → List (List Access)
  | [], _ => []
  | (stage, offset) :: rest, s =>
    stageTrace stage offset s ++ siteTrace rest (stageRun stage offset s)

theorem run_body {base : Addr} (inv : Invocation base) (sites : List (Stage × Nat))
    (included : ∀ s ∈ sites, s ∈ stageSites) {s : CPU} {start stop : Nat}
    (threaded : threads start stop sites = true)
    (initial : BodyState inv s (base + BitVec.ofNat 64 start))
    {map mapNext : SlotMap} (view : LocalView inv.cpu s.mem map)
    (plan : runPlan map (sites.map Prod.fst) = some mapNext) :
    let out := runSites sites s
    let events := siteTrace sites s
    Replay (familyAt base) s events out ∧
    events.length = stageCost sites ∧ BodyState inv out (base + BitVec.ofNat 64 stop) ∧
    LocalView inv.cpu out.mem mapNext ∧
    (∀ p, ¬ (childDataStack inv.cpu).Contains p → (∀ slot, ¬ (slotRegion inv.cpu slot).Contains p) →
      out.mem.cells p = s.mem.cells p) := by
  induction sites generalizing s start map with
  | nil =>
    simp only [threads, beq_iff_eq] at threaded
    subst stop
    have same : map = mapNext := Option.some.inj plan
    subst mapNext
    exact ⟨.nil _, rfl, initial, view, fun _ _ _ => rfl⟩
  | cons hd tail ih =>
    obtain ⟨stage, offset⟩ := hd
    simp only [threads, Bool.and_eq_true, beq_iff_eq] at threaded
    obtain ⟨rfl, later⟩ := threaded
    change (ARM64.applyMap map stage).bind (fun next => runPlan next (tail.map Prod.fst)) = some mapNext at plan
    obtain ⟨middle, updated, trailing⟩ := Option.bind_eq_some_iff.mp plan
    obtain ⟨first, next, nextView, headFrame⟩ := stage_step (included _ List.mem_cons_self) initial view updated
    obtain ⟨run, count, final, finalView, tailFrame⟩ := ih (fun x h => included x (List.mem_cons_of_mem _ h))
      later next nextView trailing
    change Replay _ _ (stageTrace stage offset s ++ siteTrace tail (stageRun stage offset s))
      (runSites tail (stageRun stage offset s)) ∧ _
    refine ⟨first.append run, ?_, final, finalView, ?_⟩
    · rw [siteTrace, List.length_append, stage_trace_length, count]
      rfl
    · intro p noNested noSlot
      exact (tailFrame p noNested noSlot).trans (headFrame p noNested (noSlot stage.result))

end Discv5.Imported.Secp256k1PointAdd.RISCV64
