import ImportedProofs.Secp256k1PointAdd.X86_64.Body

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open ARM64 (SlotMap runPlan)

def threads (current stop : Nat) : List (Stage × Nat) → Bool
  | [] => current == stop
  | (stage, offset) :: tail => (current == stageStart stage offset) && threads (offset + 5) stop tail

def bodyStart : Nat := (entry.map Instr.len).sum
def bodyEnd : Nat := 0x4fe

theorem stage_order : stageSites.map Prod.fst = stages := rfl

theorem complete_sites : threads bodyStart bodyEnd stageSites = true := by
  decide +kernel

def stageCost (sites : List (Stage × Nat)) : Nat :=
  (sites.map (fun (stage, _) => 5 + childSteps stage.operation)).sum

theorem body_cost : stageCost stageSites = 4724 := by decide +kernel

inductive BodyWalk {base : Val} (inv : Invocation base) :
    List (Stage × Nat) → Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : BodyWalk inv [] s [] s
  | step (stage : Stage) (offset : Nat) (sites : List (Stage × Nat)) {s t out : Cpu}
      {first more : List Event}
      (head : LinkedReplay (familyAt base) inv.authority s first t)
      (witness : StageWitness inv stage offset s first)
      (length : first.length = 5 + childSteps stage.operation)
      (next : t = stageOut stage offset s)
      (rest : BodyWalk inv sites t more out) :
      BodyWalk inv ((stage, offset) :: sites) s (first ++ more) out

theorem run_body {base : Val} (inv : Invocation base) (sites : List (Stage × Nat))
    (included : ∀ s ∈ sites, s ∈ stageSites) {s : Cpu} {start stop : Nat}
    (threaded : threads start stop sites = true)
    (initial : BodyState inv s (base + BitVec.ofNat 64 start))
    (images : ∀ i, loaded (imageBytes i) (imageAddress base i) s)
    {map mapNext : SlotMap} (view : LocalView inv.cpu s.mem map)
    (plan : runPlan map (sites.map Prod.fst) = some mapNext) :
    ∃ out events, LinkedReplay (familyAt base) inv.authority s events out ∧
      events.length = stageCost sites ∧ BodyState inv out (base + BitVec.ofNat 64 stop) ∧
      LocalView inv.cpu out.mem mapNext ∧ BodyWalk inv sites s events out ∧
      (∀ p, ¬ (nested inv.cpu).Contains p → (∀ slot, ¬ (stackSlot inv.cpu slot).Contains p) →
        out.mem.read p = s.mem.read p) := by
  induction sites generalizing s start map with
  | nil =>
    simp only [threads, beq_iff_eq] at threaded
    subst stop
    have same : map = mapNext := Option.some.inj plan
    subst mapNext
    exact ⟨s, [], .nil _, rfl, initial, view, .nil _, fun _ _ _ => rfl⟩
  | cons hd tail ih =>
    obtain ⟨stage, offset⟩ := hd
    simp only [threads, Bool.and_eq_true, beq_iff_eq] at threaded
    obtain ⟨rfl, later⟩ := threaded
    change (ARM64.applyMap map stage).bind (fun next => runPlan next (tail.map Prod.fst)) = some mapNext at plan
    obtain ⟨middle, updated, trailing⟩ := Option.bind_eq_some_iff.mp plan
    obtain ⟨headEvents, head, headCount, next, nextView, witness, headFrame⟩ :=
      stage_run inv (included _ List.mem_cons_self) initial images view updated
    obtain ⟨out, tailEvents, tailRun, tailCount, final, finalView, walk, tailFrame⟩ :=
      ih (fun x hx => included x (List.mem_cons_of_mem _ hx)) later next
        (fun i => head.keeps_code (inv.code i) (images i)) nextView trailing
    refine ⟨out, headEvents ++ tailEvents, head.append tailRun, ?_, final, finalView,
      .step stage offset tail head witness headCount rfl walk, ?_⟩
    · rw [List.length_append, headCount, tailCount]
      rfl
    · intro p noNested noSlot
      exact (tailFrame p noNested noSlot).trans (headFrame p noNested (noSlot stage.result))

end Discv5.Imported.Secp256k1PointAdd.X86_64
