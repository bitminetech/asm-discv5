import ImportedProofs.Discv5RandomARM64.LinearTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem step_deterministic {base : Word} {calls : BranchWords} {s a b : State}
    (first : Step (program base calls) s a) (second : Step (program base calls) s b) : a = b := by
  cases first <;> cases second <;> simp_all [no_hooks]

theorem direct_evaluation (op : Instr) (s : State) :
    execInstWithSvc (evalSvc noSyscalls) op s = execInstWithSvc noSyscalls op s := by
  have same : evalSvc noSyscalls = noSyscalls := by
    funext state
    simp [evalSvc, noSyscalls, State.setStatus]
  rw [same]

theorem evaluated {base : Word} {calls : BranchWords} (op : Instr) (s : State) :
    (program base calls).evalInst op s = execInstWithSvc noSyscalls op s := direct_evaluation op s

theorem of_one_step {base : Word} {calls : BranchWords} {s out : State} {op : Instr}
    (allowed : Admitted op) (fetched : (program base calls).fetch s.pc = some op)
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (nextLive : out.status = .Running) (run : Step (program base calls) s out) :
    Trace (program base calls) s [instructionObservation op s] out := by
  have word := loaded_fetch_of_fetch loaded fetched
  have eq := step_deterministic run (Step.exec live word)
  rw [evaluated] at eq
  exact .step allowed live word (eq ▸ .nil out nextLive)

theorem guard_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 44#64) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem) :
    Trace (program base calls) s
      [instructionObservation (.cbz .W64 false .x21 108#64) s] (afterGuard s) := by
  have f : (program base calls).fetch s.pc = _ := pc.symm ▸ guard_fetch base calls
  exact of_one_step (.inl (.inl rfl)) f loaded live live (guard_step pc live loaded)

theorem call_trace {base target : Word} {calls : BranchWords} {s : State} {i : Fin 46}
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (live : s.status = .Running) (loaded : (program base calls).CodeLoaded s.mem)
    (reloc : decode (words calls)[i.val]! = some (.bl (target - (base + BitVec.ofNat 64 (4*i.val))))) :
    Trace (program base calls) s
      [instructionObservation (.bl (target - (base + BitVec.ofNat 64 (4*i.val)))) s] (linkState s target) := by
  have f : (program base calls).fetch s.pc =
      some (.bl (target - (base + BitVec.ofNat 64 (4*i.val)))) := by
    rw [pc]
    exact (word_fetch base calls i).trans reloc
  exact of_one_step (.inl (.inr ⟨_,rfl⟩)) f loaded live live (linked_step pc reloc loaded live)

theorem copy_trace {base copy ret : Word} {calls : BranchWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation} (ran : Discv5.Copy.ARM64.Replay copy ret s events out)
    (allowed : ∀ e ∈ events, e.instruction ∈ Discv5.Copy.ARM64.instructions)
    (running : out.status = .Running) :
    ∃ trace, Trace (program base calls) s trace out := by
  induction ran with
  | done => exact ⟨[], .nil _ running⟩
  | @next s out op tail live _ fetched remainder ih =>
    have member := allowed _ List.mem_cons_self
    have same : (Discv5.Copy.ARM64.observe s op).instruction = op := by
      unfold Discv5.Copy.ARM64.observe
      split <;> rfl
    rw [same] at member
    have permitted : permittedInstruction op = true := by
      open Discv5.Copy.ARM64 in
      simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨trace, rest⟩ := ih (fun e h => allowed e (List.mem_cons_of_mem _ h)) running
    have code : (program base calls).fetchMem s.mem s.pc = some op := by
      simpa only [Program.fetchMem, no_hooks] using fetched
    have e : (Discv5.Copy.ARM64.program copy).evalInst op s = execInstWithSvc noSyscalls op s :=
      direct_evaluation op s
    exact ⟨_, .step (.inl (.inl permitted)) live code (e ▸ rest)⟩

end Discv5.Random.ARM64
