import Proofs.Discv5LocalRecordARM64Grants

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (AtSite)
open Discv5.ENREndpoint.ARM64 (within_region)
open Discv5.Bucket.ARM64 (Access)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

private def ordinary : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. | .addSubImm .. | .addSubShift .. |
    .logicalShift .. | .moveWide .. | .b .. | .bl .. | .bCond .. | .cbz .. |
    .ret .. => true
  | _ => false

private theorem own_ordinary : ∀ i : Site, ordinary instructions[i.val]! = true := by decide +kernel

private theorem copy_ordinary :
    ∀ i : Fin 12, ordinary Discv5.Copy.ARM64.instructions[i.val]! = true := by decide +kernel

private theorem other_reg (s : State) (w : Width) (r : Reg) (v : Address) :
    observedSystemState (s.writeReg w r v) = observedSystemState s := rfl

private theorem other_advance (s : State) :
    observedSystemState s.advancePC = observedSystemState s := rfl

set_option linter.unusedSimpArgs false in
private theorem ordinary_effects (p : Program) (s : State) (i : Instr) (allowed : ordinary i = true) :
    observedSystemState (p.evalInst i s) = observedSystemState s := by
  cases i <;> simp only [ordinary, Bool.false_eq_true] at allowed
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execLdp, execStp, execAddSubImm,
      execAddSubShift, execLogicalShift, execMoveWide, other_advance, other_reg]
    repeat' first | rfl | split

private theorem ordinary_eval (p q : Program) (s : State) (i : Instr) (allowed : ordinary i = true) :
    p.evalInst i s = q.evalInst i s := by
  cases i <;> simp only [ordinary, Bool.false_eq_true] at allowed <;> rfl

private theorem observe_instruction (s : State) (i : Instr) :
    (Discv5.Copy.ARM64.observe s i).instruction = i := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem observe_pc (s : State) (i : Instr) :
    (Discv5.Copy.ARM64.observe s i).pc = s.pc := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

theorem replay_native {base stop : Address} {s t : State} {trace : List Access}
    (replay : Replay base stop s trace t) :
    StepsUntil (program base) (fun x => x.pc = stop) s t ∧
      observedSystemState t = observedSystemState s := by
  induction replay with
  | done => exact ⟨.refl _, rfl⟩
  | next site ready before _ fetched _ ih =>
    exact ⟨.step before (.exec ready fetched) ih.1,
      ih.2.trans (ordinary_effects _ _ _ (own_ordinary site))⟩

private theorem copy_replay_native {s a b : State} {trace : List Discv5.Copy.ARM64.Observation}
    {link : Address} (entry : Entry s)
    (run : Discv5.Copy.ARM64.Replay (copyPC s.pc) link a trace b)
    (code : ∀ e ∈ trace, AtSite (copyPC s.pc) e) :
    StepsUntil (program s.pc) (fun x => x.pc = retPC s) a b ∧
      observedSystemState b = observedSystemState a := by
  induction run with
  | done => exact ⟨.refl _, rfl⟩
  | @next current t instruction rest ready _ fetched _ ih =>
    let e := Discv5.Copy.ARM64.observe current instruction
    have site := code e (List.mem_cons_self ..)
    have before : current.pc ≠ retPC s := by
      intro same
      apply entry.retOutside.2
      have start : Discv5.Copy.ARM64.Within (copyPC s.pc) 48 current.pc := by
        have first := site.code_byte (by decide : 0 < 4)
        change Discv5.Copy.ARM64.Within (copyPC s.pc) 48
          ((Discv5.Copy.ARM64.observe current instruction).pc + 0#64) at first
        simpa only [observe_pc, BitVec.add_zero] using first
      rw [← same]
      exact within_region _ entry.copyValid start
    obtain ⟨i, _, opcode⟩ := site
    have op : instruction = Discv5.Copy.ARM64.instructions[i.val]! :=
      (observe_instruction current instruction).symm.trans opcode
    have allowed : ordinary instruction = true := op.symm ▸ copy_ordinary i
    have ret := ih (fun edge found => code edge (List.mem_cons_of_mem _ found))
    have actual : (program s.pc).fetchMem current.mem current.pc = some instruction := fetched
    have eval := ordinary_eval (program s.pc) (Discv5.Copy.ARM64.program (copyPC s.pc)) current instruction allowed
    have stepped : Step (program s.pc) current ((Discv5.Copy.ARM64.program (copyPC s.pc)).evalInst instruction current) :=
      eval ▸ .exec ready actual
    exact ⟨.step before stepped ret.1, ret.2.trans (ordinary_effects _ _ _ allowed)⟩

private theorem steps_append {p : Program} {stop : State → Prop} {a b c : State}
    (head : StepsUntil p stop a b) (tail : StepsUntil p stop b c) : StepsUntil p stop a c := by
  induction head with
  | refl => exact tail
  | step before move _ ih => exact .step before move (ih tail)

theorem invocation_native {s t : State} {trace : Transcript} (copy : CheckedCopy)
    (entry : Entry s) (ran : Completed s t trace) :
    StepsUntil (program s.pc) (fun x => x.pc = retPC s) s t ∧
      observedSystemState t = observedSystemState s := by
  have exactTrace := trace_exact copy entry ran
  cases ran with
  | short native _ => exact replay_native native
  | copied pre start _ child suffix _ =>
    have fits := call_requires_room entry pre start
    have shape := congrArg Transcript.copy exactTrace
    unfold expectedTrace at shape
    rw [if_pos fits] at shape
    have head := replay_native pre
    have run := child.1
    rw [start] at run
    have mid := copy_replay_native entry run (by
      intro e seen
      have canonical : e ∈ copyTrace s := by
        change e ∈ (successTrace s (copyTrace s)).copy
        rw [← shape]
        exact seen
      exact (Discv5.Copy.ARM64.callFacts canonical).1)
    have tail := replay_native suffix
    exact ⟨steps_append head.1 (steps_append mid.1 tail.1), tail.2.trans (mid.2.trans head.2)⟩

private theorem noHooks (base pc : Address) : (program base).externAt? pc = none := rfl

private theorem step_deterministic {base : Address} {s t u : State}
    (first : Step (program base) s t) (second : Step (program base) s u) : t = u := by
  cases first <;> cases second <;> simp_all [noHooks]

theorem first_return_unique {base link : Address} {s t u : State}
    (left : StepsUntil (program base) (fun x => x.pc = link) s t) (leftRet : t.pc = link)
    (right : StepsUntil (program base) (fun x => x.pc = link) s u) (rightRet : u.pc = link) :
    t = u := by
  induction left generalizing u with
  | refl =>
    cases right with
    | refl => rfl
    | step cont _ _ => exact False.elim (cont leftRet)
  | step before next _ ih =>
    cases right with
    | refl => exact False.elim (before rightRet)
    | step _ other rest =>
      have same := step_deterministic next other
      cases same
      exact ih leftRet rest rightRet

end Discv5.LocalRecord.ARM64
