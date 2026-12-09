import Proofs.Discv5IPLANRISCV64Replay
import Proofs.Discv5IPLANRISCV64Defined

namespace Discv5.IPLAN.RISCV64

set_option linter.unusedSimpArgs false
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

theorem observe_lifted_on {s : Machine} (base : Address) (i : Slot) (rf : Registers)
    (available : List GPR) (known : AgreesOn s rf available)
    (sources : ∀ r ∈ (localAt i).sources, r ∈ available) :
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
    | have a0 : s.regs.get? .x10 = some (rf .a0) := known .a0 (sources .a0 (by simp [localAt, siteEq, Local.sources, lowerToLocal, GPR.ofNumber]))
      simp only [show (10#5 = 10#5) from rfl, if_true, a0]
      rfl
    | have a2 : s.regs.get? .x12 = some (rf .a2) := known .a2 (sources .a2 (by simp [localAt, siteEq, Local.sources, lowerToLocal, GPR.ofNumber]))
      simp only [show ¬(12#5 = 10#5) by decide, if_false, a2]
      rfl


structure PartialStepFacts (place : Placement) (base stop : Address) (i : Slot) (rf : Registers)
    (available : List GPR) (s t : Machine) : Prop where
  replay : Replay base stop s [observationAt base ⟨i, (localAt i).read rf⟩] t
  pc : t.regs.get? .PC = some (nextTarget base stop i rf)
  next : t.regs.get? .nextPC = some (nextTarget base stop i rf)
  known : AgreesOn t ((localAt i).update rf place.mapping) ((localAt i).destinations ++ available)
  untouched : ∀ r, r ∉ (localAt i).destinations → r.read t = r.read s
  kept : Kept s t
  memory : t.mem = s.mem

theorem at_site_on {place : Placement} {base p stop : Address} {s initial : Machine}
    (env : Environment place base p stop initial) (stable : Stable place base p initial s)
    (i : Slot) (rf : Registers) (available : List GPR) (known : AgreesOn s rf available)
    (zero : GPR.zero ∈ available) (sources : ∀ r ∈ (localAt i).sources, r ∈ available) (atPC : s.regs.get? .PC = some (sitePC base i))
    (atLink : rf .ra = stop) (loan : ReadGranted p ((localAt i).read rf)) :
    ∃ t, PartialStepFacts place base stop i rf available s t := by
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
  have beforeKnown := agreesOn_putNext known next
  have beforePC : before.regs.get? .PC = some cur :=
    (read_put_other s .nextPC .PC next (by decide)).trans atPC
  have beforeNext : before.regs.get? .nextPC = some next := read_put s .nextPC next
  obtain ⟨updated, effect, final⟩ := native_scalar_on env.boundary beforeStable (localAt i)
    (slot_destination i) rf available beforeKnown zero sources cur next beforePC beforeNext loan aligned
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
  refine ⟨t, ?_, ?_, ?_, agreesOn_putPC final.known target, ?_,
    (beforeKept.trans final.kept).trans (put_keeps updated .PC target rfl), final.memory⟩
  · rw [← observe_lifted_on base i rf available known sources]
    exact .next _ (site_listed i) atPC running fetched decoded retire (.done _)
  · rw [← targetEq]
    exact read_put updated .PC target
  · rw [← targetEq, read_put_other updated .PC .nextPC target (by decide)]
    exact final.next
  · intro r other
    rw [GPR.read_putPC, final.untouched r other]
    cases r
    all_goals first | rfl | exact read_put_other _ _ _ _ (by decide)


inductive PartialScript (place : Placement) (base p stop : Address) (initial : Machine) :
    Machine → List Footprint → Machine → Prop where
  | done (s : Machine) : PartialScript place base p stop initial s [] s
  | next {s t u : Machine} {tail : List Footprint} (i : Slot) (rf : Registers) (available : List GPR)
      (stable : Stable place base p initial s) (known : AgreesOn s rf available)
      (zero : GPR.zero ∈ available) (sources : ∀ r ∈ (localAt i).sources, r ∈ available)
      (atPC : s.regs.get? .PC = some (sitePC base i)) (atLink : rf .ra = stop)
      (loan : ReadGranted p ((localAt i).read rf))
      (head : PartialStepFacts place base stop i rf available s t)
      (rest : PartialScript place base p stop initial t tail u) :
      PartialScript place base p stop initial s (⟨i, (localAt i).read rf⟩ :: tail) u

theorem eval_replay_on {place : Placement} {base p stop : Address} {initial : Machine}
    (env : Environment place base p stop initial) :
    ∀ fuel i (rf : Registers) (s : Machine) (out : Result) safetyFuel (available : List GPR),
      eval place.mapping fuel i rf = some out →
      Stable place base p initial s → AgreesOn s rf available →
      GPR.zero ∈ available → GPR.ra ∈ available → GPR.a0 ∈ available →
      definedPaths safetyFuel i available = true → s.regs.get? .PC = some (sitePC base i) →
      rf .ra = stop → (∀ e ∈ out.events, ReadGranted p e.read) →
      ∃ t finalAvailable, PartialScript place base p stop initial s out.events t ∧
        t.regs.get? .PC = some stop ∧ AgreesOn t out.registers finalAvailable ∧ GPR.a0 ∈ finalAvailable ∧ Kept s t ∧ t.mem = s.mem := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rf s out safetyFuel available result
    have impossible : (none : Option Result) ≠ some out := by simp
    exact (impossible result).elim
  | succ fuel ih =>
    intro i rf s out safetyFuel available result stable known zero ra a0 safe atPC atLink grants
    cases safetyFuel with
    | zero => simp [definedPaths] at safe
    | succ safetyFuel =>
      let seen : Footprint := ⟨i, (localAt i).read rf⟩
      let newRegisters := (localAt i).update rf place.mapping
      cases edge : successor i rf with
      | none =>
        have exactOut : out = ⟨newRegisters, [seen]⟩ := by
          simpa only [eval, edge] using (Option.some.inj (show some ⟨newRegisters, [seen]⟩ = some out by
            simpa only [eval, edge] using result)).symm
        subst out
        have grant := grants seen (by simp)
        obtain ⟨t, step⟩ := at_site_on env stable i rf available known zero (definedPaths_sources safe) atPC atLink grant
        have exit := step.pc
        simp only [nextTarget, edge] at exit
        exact ⟨t, (localAt i).destinations ++ available,
          .next i rf available stable known zero (definedPaths_sources safe) atPC atLink grant step (.done _),
          exit, step.known, List.mem_append_right _ a0, step.kept, step.memory⟩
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
          obtain ⟨mid, step⟩ := at_site_on env stable i rf available known zero (definedPaths_sources safe) atPC atLink grant
          have atNext := step.pc
          simp only [nextTarget, edge] at atNext
          have agreement := step.known
          have kept := step.kept
          have memory := step.memory
          have linkPreserved : newRegisters .ra = stop := by
            have a : mid.regs.get? .x1 = some (newRegisters .ra) := agreement .ra (List.mem_append_right _ ra)
            have b : s.regs.get? .x1 = some (rf .ra) := known .ra ra
            rw [kept.registers .x1 rfl, b] at a
            exact (Option.some.inj a).symm.trans atLink
          obtain ⟨t, finalAvailable, suffix, exit, final, finalA0, frame, sameMemory⟩ :=
            ih j newRegisters mid tail safetyFuel ((localAt i).destinations ++ available) subrun
              (stable.trans (stable_same kept memory)) agreement (List.mem_append_right _ zero)
              (List.mem_append_right _ ra) (List.mem_append_right _ a0) (definedPaths_successor safe edge) atNext linkPreserved
              (fun e member => grants e (List.mem_cons_of_mem seen member))
          exact ⟨t, finalAvailable, .next i rf available stable known zero (definedPaths_sources safe) atPC atLink grant step suffix,
            exit, final, finalA0, kept.trans frame, sameMemory.trans memory⟩

theorem PartialScript.replay {place : Placement} {base p stop : Address} {initial s t : Machine}
    {events : List Footprint} (path : PartialScript place base p stop initial s events t) :
    Replay base stop s (events.map (observationAt base)) t := by
  induction path with
  | done => exact .done _
  | next _ _ _ _ _ _ _ _ _ _ head _ ih => exact head.replay.append ih


end Discv5.IPLAN.RISCV64
