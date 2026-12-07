import Proofs.Discv5IPLANRISCV64Scalar
import Proofs.Discv5IPLANRISCV64Flow

namespace Discv5.IPLAN.RISCV64

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

structure Environment (place : Placement) (base p stop : Address) (initial : Machine) : Prop where
  boundary : LinuxBoundary place base p initial
  image : ImageMapped place.mapping base imageBytes
  extent : (code base).Valid
  alignment : base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ¬(code base).Contains stop

theorem observe_lifted {s : Machine} (base : Address) (i : Slot) (rf : Registers)
    (known : agrees s rf) :
    observe base (siteAt i) s = observationAt base ⟨i, (localAt i).read rf⟩ := by
  have present : siteAt i ∈ sites := site_listed i
  unfold observe observationAt sitePC localAt
  generalize siteEq : siteAt i = site at present ⊢
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    first
    | have a0 : s.regs.get? .x10 = some (rf .a0) := known .a0
      simp only [show (10#5 = 10#5) from rfl, if_true, a0]
      rfl
    | have a2 : s.regs.get? .x12 = some (rf .a2) := known .a2
      simp only [show ¬(12#5 = 10#5) by decide, if_false, a2]
      rfl

def nextTarget (base stop : Address) (i : Slot) (rf : Registers) : Address :=
  match successor i rf with
  | none => stop
  | some j => sitePC base j

structure StepFacts (place : Placement) (base stop : Address) (i : Slot) (rf : Registers)
    (s t : Machine) : Prop where
  replay : Replay base stop s [observationAt base ⟨i, (localAt i).read rf⟩] t
  pc : t.regs.get? .PC = some (nextTarget base stop i rf)
  next : t.regs.get? .nextPC = some (nextTarget base stop i rf)
  known : agrees t ((localAt i).update rf place.mapping)
  kept : Kept s t
  memory : t.mem = s.mem

inductive Script (place : Placement) (base p stop : Address) (initial : Machine) :
    Machine → List Footprint → Machine → Prop where
  | done (s : Machine) : Script place base p stop initial s [] s
  | next {s t u : Machine} {tail : List Footprint} (i : Slot) (rf : Registers)
      (stable : Stable place base p initial s) (known : agrees s rf)
      (atPC : s.regs.get? .PC = some (sitePC base i)) (atLink : rf .ra = stop)
      (loan : ReadGranted p ((localAt i).read rf))
      (head : StepFacts place base stop i rf s t)
      (rest : Script place base p stop initial t tail u) :
      Script place base p stop initial s (⟨i, (localAt i).read rf⟩ :: tail) u

theorem at_site {place : Placement} {base p stop : Address} {s initial : Machine}
    (env : Environment place base p stop initial) (stable : Stable place base p initial s)
    (i : Slot) (rf : Registers) (known : agrees s rf) (atPC : s.regs.get? .PC = some (sitePC base i))
    (atLink : rf .ra = stop) (loan : ReadGranted p ((localAt i).read rf)) :
    ∃ t, StepFacts place base stop i rf s t := by
  let cur := sitePC base i
  let next := cur + straightOffset i
  let before := put s .nextPC next
  let target := (localAt i).target rf cur next
  have targetEq : target = nextTarget base stop i rf := by
    change (localAt i).target rf (sitePC base i) (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) = _
    rw [target_matches, atLink]
    unfold nextTarget
    cases successor i rf <;> rfl
  have aligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [targetEq]
    unfold nextTarget
    cases successor i rf with
    | none => exact env.returnAligned
    | some j => exact site_halfword env.alignment j
  have beforeKept : Kept s before := put_keeps s .nextPC next rfl
  have beforeStable := stable.trans (stable_same beforeKept (show before.mem = s.mem from rfl))
  have beforeKnown := putNext_agrees known next
  have beforePC : before.regs.get? .PC = some cur :=
    (read_put_other s .nextPC .PC next (by decide)).trans atPC
  have beforeNext : before.regs.get? .nextPC = some next := read_put s .nextPC next
  obtain ⟨updated, effect, final⟩ := native_scalar env.boundary beforeStable (localAt i)
    (slot_destination i) rf beforeKnown cur next beforePC beforeNext loan aligned
  let t := put updated .PC target
  have retire := retire_site i cur target atPC effect final.next
  have codePC : (code base).Contains cur :=
    offset_in_region env.extent (site_offset i)
  have running : pc s ≠ stop := by
    have same : pc s = cur := by simp [pc, atPC, cur]
    exact fun atStop => env.returnOutside ((same.symm.trans atStop) ▸ codePC)
  have fetched := Discv5.RISCV64.LinkedFetch.fetch_site env.extent env.alignment env.image
    (env.boundary.profile s stable).1
    (fun a w width spans => (env.boundary.fetchRAM s stable a w width spans).ordinary)
    (site_geometry i) atPC
  have decoded := decoded_with_extensions s (env.boundary.profile s stable).1
    (env.boundary.profile s stable).2 (site_listed i)
  refine ⟨t, ?_, ?_, ?_, putPC_agrees final.known target,
    (beforeKept.trans final.kept).trans (put_keeps updated .PC target rfl), final.memory⟩
  · rw [← observe_lifted base i rf known]
    exact .next _ (site_listed i) atPC running fetched decoded retire (.done _)
  · rw [← targetEq]
    exact read_put updated .PC target
  · rw [← targetEq, read_put_other updated .PC .nextPC target (by decide)]
    exact final.next

theorem Replay.append {base stop : Address} {s t u : Machine} {left right : List Observation}
    (a : Replay base stop s left t) (b : Replay base stop t right u) :
    Replay base stop s (left ++ right) u := by
  induction a with
  | done => exact b
  | next i member pc inside fetched decoded retired _ ih =>
    exact .next i member pc inside fetched decoded retired (ih b)

theorem eval_replay {place : Placement} {base p stop : Address} {initial : Machine}
    (env : Environment place base p stop initial) :
    ∀ fuel i (rf : Registers) (s : Machine) (out : Result),
      eval place.mapping fuel i rf = some out →
      Stable place base p initial s → agrees s rf → s.regs.get? .PC = some (sitePC base i) →
      rf .ra = stop → (∀ e ∈ out.events, ReadGranted p e.read) →
      ∃ t, Script place base p stop initial s out.events t ∧
        t.regs.get? .PC = some stop ∧ agrees t out.registers ∧ Kept s t ∧ t.mem = s.mem := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rf s out result
    have impossible : (none : Option Result) ≠ some out := by simp
    exact (impossible result).elim
  | succ fuel ih =>
    intro i rf s out result stable known atPC atLink grants
    let seen : Footprint := ⟨i, (localAt i).read rf⟩
    let newRegisters := (localAt i).update rf place.mapping
    cases edge : successor i rf with
    | none =>
      have exactOut : out = ⟨newRegisters, [seen]⟩ := by
        simpa only [eval, edge] using (Option.some.inj (show some ⟨newRegisters, [seen]⟩ = some out by
          simpa only [eval, edge] using result)).symm
      subst out
      have grant := grants seen (by simp)
      obtain ⟨t, step⟩ := at_site env stable i rf known atPC atLink grant
      have exit := step.pc
      simp only [nextTarget, edge] at exit
      exact ⟨t, .next i rf stable known atPC atLink grant step (.done _),
        exit, step.known, step.kept, step.memory⟩
    | some j =>
      cases subrun : eval place.mapping fuel j newRegisters with
      | none =>
        have computed : (eval place.mapping fuel j newRegisters).map
            (fun r => ⟨r.registers, seen :: r.events⟩) = some out := by
          simpa only [eval, edge] using result
        have h : (none : Option Result) = some out := by rw [subrun] at computed; exact computed
        contradiction
      | some tail =>
        have exactOut : out = ⟨tail.registers, seen :: tail.events⟩ := by
          have computed : (eval place.mapping fuel j newRegisters).map
              (fun r => ⟨r.registers, seen :: r.events⟩) = some out := by
            simpa only [eval, edge] using result
          rw [subrun, Option.map_some] at computed
          have h : some ⟨tail.registers, seen :: tail.events⟩ = some out := computed
          exact (Option.some.inj h).symm
        subst out
        have grant := grants seen (by simp)
        obtain ⟨mid, step⟩ := at_site env stable i rf known atPC atLink grant
        have atNext := step.pc
        simp only [nextTarget, edge] at atNext
        have agreement := step.known
        have kept := step.kept
        have memory := step.memory
        have linkPreserved : newRegisters .ra = stop := by
          have a : mid.regs.get? .x1 = some (newRegisters .ra) := agreement .ra
          have b : s.regs.get? .x1 = some (rf .ra) := known .ra
          rw [kept.registers .x1 rfl, b] at a
          exact (Option.some.inj a).symm.trans atLink
        obtain ⟨t, suffix, exit, final, frame, sameMemory⟩ :=
          ih j newRegisters mid tail subrun (stable.trans (stable_same kept memory)) agreement atNext linkPreserved
            (fun e member => grants e (List.mem_cons_of_mem seen member))
        exact ⟨t, .next i rf stable known atPC atLink grant step suffix,
          exit, final, kept.trans frame, sameMemory.trans memory⟩

theorem Script.replay {place : Placement} {base p stop : Address} {initial s t : Machine}
    {events : List Footprint} (path : Script place base p stop initial s events t) :
    Replay base stop s (events.map (observationAt base)) t := by
  induction path with
  | done => exact .done _
  | next _ _ _ _ _ _ _ head _ ih => exact head.replay.append ih

end Discv5.IPLAN.RISCV64
