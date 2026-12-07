import Proofs.Discv5ShellSockaddrRISCV64LinuxMemory
import Proofs.Discv5ShellSockaddrRISCV64LinuxFlow

namespace Discv5.ShellSockaddr.RISCV64.Linux

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

structure Environment (place : Placement) (base p dst stop : Address) (initial : Machine) : Prop where
  boundary : LinuxBoundary place base p dst initial
  image : ImageMapped place.mapping base imageBytes
  extent : (code base).Valid
  alignment : base.toNat % 4 = 0
  returnAligned : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ¬(code base).Contains stop

theorem observe_lifted {s : Machine} (base : Address) (i : Slot) (rf : Registers)
    (known : agrees s rf) :
    observe base (siteAt i) s = observationAt base ⟨i, (localAt i).read rf, (localAt i).write rf⟩ := by
  have present : siteAt i ∈ sites := site_listed i
  have sourceValue : source s = rf .a0 := by simp only [source, show s.regs.get? .x10 = some (rf .a0) from known .a0, Option.getD_some]
  have destinationValue : destination s = rf .a2 := by simp only [destination, show s.regs.get? .x12 = some (rf .a2) from known .a2, Option.getD_some]
  unfold observe observationAt sitePC localAt
  generalize siteEq : siteAt i = site at present ⊢
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [sourceValue]; rfl) | (rw [destinationValue]; rfl)

def nextTarget (base stop : Address) (i : Slot) (rf : Registers) : Address :=
  match successor i rf with
  | none => stop
  | some j => sitePC base j

structure StepFacts (place : Placement) (base stop : Address) (i : Slot) (rf : Registers)
    (s t : Machine) : Prop where
  replay : Replay base stop s [observationAt base ⟨i, (localAt i).read rf, (localAt i).write rf⟩] t
  pc : t.regs.get? .PC = some (nextTarget base stop i rf)
  next : t.regs.get? .nextPC = some (nextTarget base stop i rf)
  known : agrees t ((localAt i).update rf place.mapping)
  kept : Kept s t
  memory : t.mem = (storeEffect place s ((localAt i).write rf)).mem

inductive Script (place : Placement) (base p dst stop : Address) (initial : Machine) :
    Machine → List Footprint → Machine → Prop where
  | done (s : Machine) : Script place base p dst stop initial s [] s
  | next {s t u : Machine} {tail : List Footprint} (i : Slot) (rf : Registers)
      (stable : Stable place base p initial s) (known : agrees s rf)
      (atPC : s.regs.get? .PC = some (sitePC base i)) (atLink : rf .ra = stop)
      (loan : ReadGranted p ((localAt i).read rf)) (out : WriteGranted dst ((localAt i).write rf))
      (head : StepFacts place base stop i rf s t)
      (rest : Script place base p dst stop initial t tail u) :
      Script place base p dst stop initial s (⟨i, (localAt i).read rf, (localAt i).write rf⟩ :: tail) u

theorem at_site {place : Placement} {base p dst stop : Address} {s initial : Machine}
    (env : Environment place base p dst stop initial) (stable : Stable place base p initial s)
    (i : Slot) (rf : Registers) (known : agrees s rf) (atPC : s.regs.get? .PC = some (sitePC base i))
    (atLink : rf .ra = stop) (loan : ReadGranted p ((localAt i).read rf)) (out : WriteGranted dst ((localAt i).write rf)) :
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
    (slot_destination i) rf beforeKnown cur next beforePC beforeNext loan out aligned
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
    (beforeKept.trans final.kept).trans (put_keeps updated .PC target rfl), ?_⟩
  · rw [← observe_lifted base i rf known]
    exact .next _ (site_listed i) atPC running fetched decoded retire (.done _)
  · rw [← targetEq]
    exact read_put updated .PC target
  · rw [← targetEq, read_put_other updated .PC .nextPC target (by decide)]
    exact final.next
  · change updated.mem = _
    have memory := final.memory
    cases w : (localAt i).write rf
    · rw [w] at memory
      exact memory
    · rw [w] at memory
      exact memory


theorem Replay.append {base stop : Address} {s t u : Machine} {left right : List Observation}
    (a : Replay base stop s left t) (b : Replay base stop t right u) :
    Replay base stop s (left ++ right) u := by
  induction a with
  | done => exact b
  | next i member pc inside fetched decoded retired _ ih =>
    exact .next i member pc inside fetched decoded retired (ih b)

private theorem writeEvents_mem {place : Placement} {s t : Machine}
    (same : s.mem = t.mem) (events : List Footprint) :
    (writeEvents place s events).mem = (writeEvents place t events).mem := by
  induction events generalizing s t with
  | nil => exact same
  | cons e es ih =>
    unfold writeEvents
    simp only [List.foldl_cons]
    apply ih
    cases w : e.write
    · simpa only [w, Option.map_none, Option.getD_none] using same
    · rename_i payload
      simp only [w, Option.map_some, Option.getD_some, Store.commit, writeRAM]
      rw [same]

theorem eval_replay {place : Placement} {base p dst stop : Address} {initial : Machine}
    (env : Environment place base p dst stop initial) :
    ∀ fuel i (rf : Registers) (s : Machine) (out : Result),
      eval place.mapping fuel i rf = some out →
      Stable place base p initial s → agrees s rf → s.regs.get? .PC = some (sitePC base i) →
      rf .ra = stop → (∀ e ∈ out.events, ReadGranted p e.read ∧ WriteGranted dst e.write) →
      ∃ t, Script place base p dst stop initial s out.events t ∧
        t.regs.get? .PC = some stop ∧ agrees t out.registers ∧ Kept s t ∧ t.mem = (writeEvents place s out.events).mem := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rf s out result
    have impossible : (none : Option Result) ≠ some out := by simp
    exact (impossible result).elim
  | succ fuel ih =>
    intro i rf s out result stable known atPC atLink grants
    let seen : Footprint := ⟨i, (localAt i).read rf, (localAt i).write rf⟩
    let newRegisters := (localAt i).update rf place.mapping
    cases edge : successor i rf with
    | none =>
      have exactOut : out = ⟨newRegisters, [seen]⟩ := by
        simpa only [eval, edge] using (Option.some.inj (show some ⟨newRegisters, [seen]⟩ = some out by
          simpa only [eval, edge] using result)).symm
      subst out
      have grant := grants seen (by simp)
      obtain ⟨t, step⟩ := at_site env stable i rf known atPC atLink grant.1 grant.2
      have exit := step.pc
      simp only [nextTarget, edge] at exit
      exact ⟨t, .next i rf stable known atPC atLink grant.1 grant.2 step (.done _),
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
        obtain ⟨mid, step⟩ := at_site env stable i rf known atPC atLink grant.1 grant.2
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
          ih j newRegisters mid tail subrun (stable.trans (stable_effect env.boundary _ grant.2 kept memory)) agreement atNext linkPreserved
            (fun e member => grants e (List.mem_cons_of_mem seen member))
        exact ⟨t, .next i rf stable known atPC atLink grant.1 grant.2 step suffix,
          exit, final, kept.trans frame, sameMemory.trans (writeEvents_mem memory _)⟩

theorem Script.replay {place : Placement} {base p dst stop : Address} {initial s t : Machine}
    {events : List Footprint} (path : Script place base p dst stop initial s events t) :
    Replay base stop s (events.map (observationAt base)) t := by
  induction path with
  | done => exact .done _
  | next _ _ _ _ _ _ _ _ head _ ih => exact head.replay.append ih

end Discv5.ShellSockaddr.RISCV64.Linux
