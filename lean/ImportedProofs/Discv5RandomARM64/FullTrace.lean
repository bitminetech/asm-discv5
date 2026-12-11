import ImportedProofs.Discv5RandomARM64.IterationTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word returned)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem Iteration.deterministic {base sha copy : Word} {calls : BranchWords} {s l r : State}
    {fpcr : BitVec 32} {sl sr : List InstructionObservation} {cl cr : List Discv5.Copy.ARM64.Observation}
    (first : Iteration base sha copy calls s l (message s) fpcr sl cl)
    (second : Iteration base sha copy calls s r (message s) fpcr sr cr) : l = r ∧ sl = sr ∧ cl = cr := by
  obtain ⟨a, p, head, ready, done, rfl⟩ := first.child
  obtain ⟨b, q, tail, _, other, rfl⟩ := second.child
  have same := Option.some.inj (head.actualReturn.symm.trans tail.actualReturn)
  subst b
  have trace := Option.some.inj (head.trace.symm.trans tail.trace)
  have shaEq := congrArg Prod.snd trace
  obtain ⟨out, events, _, _, _, _, unique, _⟩ :=
    _root_.ARM64.discv5_copy.equal.termination (copyInput a copy) ready
  obtain ⟨sameP,sameCl⟩ := unique p cl done
  obtain ⟨sameQ,sameCr⟩ := unique q cr other
  exact ⟨congrArg (resumeLoop base) (sameP.trans sameQ.symm),shaEq,sameCl.trans sameCr.symm⟩

theorem LoopRun.deterministic {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32} {s l r : State}
    (first : LoopRun base sha copy calls fpcr s l) (second : LoopRun base sha copy calls fpcr s r) : l = r := by
  induction first generalizing r with
  | zero empty _ =>
    cases second with
    | zero => rfl
    | more positive _ _ => exact False.elim (positive empty)
  | more positive prefixPath _ ih =>
    cases second with
    | zero empty _ => exact False.elim (positive empty)
    | more _ other rest =>
      have mid := (prefixPath.deterministic other).1
      exact ih (mid.symm ▸ rest)

theorem LoopRun.trace {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32} {s out : State}
    (path : LoopRun base sha copy calls fpcr s out)
    (reloc : Relocations base sha copy calls) (body : BodyAuthority base sha copy calls s)
    (pc : s.pc = base + 44#64) : ∃ events, Trace (program base calls) s events out := by
  induction path with
  | zero _ _ => exact ⟨_,guard_trace pc body.live body.ownLoaded⟩
  | more positive first remainder ih =>
    have effects := block_effect body first
    obtain ⟨_,head⟩ := iteration_trace reloc body pc positive first
    obtain ⟨_,rest⟩ := ih (next_body body effects) effects.pc
    exact ⟨_,head.append rest⟩

theorem Serial.trace {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    (entry : Entry base sha copy calls s) (run : Serial base sha copy calls s out fpcr) :
    ∃ events, Trace (program base calls) s events out := by
  obtain ⟨mid,loop,rfl⟩ := run.loop
  have body := loop_entry_authority entry
  have atStart := (initial_steps entry).2
  obtain ⟨goal,other,effect⟩ := finish_loop fpcr entry.relocated (loopStart s) body atStart
  have eq := loop.deterministic other
  subst goal
  obtain ⟨_,prefixPath⟩ := initial_trace entry
  obtain ⟨_,iterations⟩ := loop.trace entry.relocated body atStart
  obtain ⟨_,returnPath⟩ := final_trace entry effect
  exact ⟨_,prefixPath.append (iterations.append returnPath)⟩

theorem Serial.deterministic {base sha copy : Word} {calls : BranchWords} {s l r : State} {fpcr : BitVec 32}
    (first : Serial base sha copy calls s l fpcr) (second : Serial base sha copy calls s r fpcr) : l = r := by
  obtain ⟨a,ra,rfl⟩ := first.loop
  obtain ⟨b,rb,rfl⟩ := second.loop
  exact congrArg returned (ra.deterministic rb)

end Discv5.Random.ARM64
