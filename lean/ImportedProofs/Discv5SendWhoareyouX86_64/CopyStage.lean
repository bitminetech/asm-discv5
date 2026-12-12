import ImportedProofs.Discv5SendWhoareyouX86_64.CopyEntry

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Copy.X86_64 (readBytes)

structure CopyStage (p : Program) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (branch : Callee) (pre : Cpu) where
  result : Cpu
  observations : List Discv5.Copy.X86_64.Observation
  resident : Images p result
  live : result.ms = none
  resume : result.rip = branch.resume p.base
  stack : result.regs.rsp = pre.regs.rsp
  kept : Discv5.Copy.X86_64.kept result = Discv5.Copy.X86_64.kept (called pre p.copy)
  cost : observations.length = (called pre p.copy).regs.rdx.toNat + 4
  bytes : readBytes result.mem (called pre p.copy).regs.rdi (called pre p.copy).regs.rdx.toNat =
    Discv5.Copy.reference
      (readBytes (called pre p.copy).mem (called pre p.copy).regs.rsi (called pre p.copy).regs.rdx.toNat)
  returnValue : result.regs.rax = (called pre p.copy).regs.rdi + (called pre p.copy).regs.rdx
  frame : ∀ x, ¬(Discv5.Copy.X86_64.destination (called pre p.copy)).Contains x →
    result.mem.read x = (called pre p.copy).mem.read x
  certified : ∃ grants, Discv5.Copy.X86_64.Entry grants (called pre p.copy) ∧
    Discv5.Copy.X86_64.Completed (called pre p.copy) result observations
  continuation : Discv5.Copy.X86_64.continuation (called pre p.copy) = branch.resume p.base
  scheduled : ∀ mem, KeepsBorrowed scope pre.mem.read mem.read →
    ∃ afterCall finalMem,
      Scheduled p.base p.words env tick {pre with mem := mem}
        [CallEvent branch p.base p.copy p.ctr p.send pre] {called pre p.copy with mem := afterCall} ∧
      CopySchedule.Scheduled p.copy (branch.resume p.base) env (tick + 1)
        {called pre p.copy with mem := afterCall} observations {result with mem := finalMem} ∧
      KeepsBorrowed scope result.mem.read finalMem.read

theorem CopyStage.platform {p : Program} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {branch : Callee} {pre : Cpu} (stage : CopyStage p scope env tick branch pre) :
    PlatformEffects pre stage.result := by
  have same {γ : Type} (f : Cpu → γ) := congrArg f stage.kept
  exact ⟨same (·.flags.df), same (·.fsBase), same (·.gsBase), same (·.oracle.bits)⟩

theorem Entry.copy_stage {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} {branch : Callee} (entry : Entry p a actual s challenge)
    (kind : CopyBranch branch)
    (call : CallEntry branch p.base p.copy p.ctr p.send p.words before)
    (layout : CopyLayout s (called before p.copy) branch)
    (images : Images p before) (forward : before.flags.df = false)
    (position : before.regs.rsp = s.regs.rsp - 56#64)
    (env : Environment (p.scope s actual)) (tick : Nat) :
    Nonempty (CopyStage p (p.scope s actual) env tick branch before) := by
  have target : branch.destination p.copy p.ctr p.send = p.copy := by
    rcases kind with rfl | rfl | rfl <;> rfl
  have calledImages := entry.called_images images position p.copy
  have ready := entry.copy_ready kind call layout calledImages forward
  obtain ⟨out, obs, _, run, live, resume, stack, kept, cost, ⟨bytes, result⟩, _, frame⟩ :=
    copy_child call target ready
  obtain ⟨text, source, stackSlot, dest⟩ :=
    borrow_copy (base := p.base) (ctr := p.ctr) (send := p.send) (capacity := actual)
      layout kind (rfl : (called before p.copy).rip = p.copy) entry.stack entry.scratch
      entry.challenge.valid entry.slotScratch
  have outImages : Images p out := entry.images_of_frame calledImages (fun x shared =>
    frame x (fun wrote => entry.noAlias x shared (dest x wrote)))
  refine ⟨⟨out, obs, outImages, live, resume, stack, kept, cost, bytes, result, frame, ⟨_, ready, run⟩, ?_, ?_⟩⟩
  · have back := call.continuation
    rw [target] at back
    exact back
  · intro mem held
    obtain ⟨afterCall, first, afterHeld⟩ :=
      call_schedule call position entry.stack entry.ownCode env tick mem held
    simp only [target] at first afterHeld
    obtain ⟨afterCopy, second, finalHeld⟩ := CopySchedule.completed ready run env
      text source stackSlot dest (tick + 1) afterCall afterHeld
    have back : Discv5.Copy.X86_64.continuation (called before p.copy) = branch.resume p.base := by
      have h := call.continuation
      rw [target] at h
      exact h
    rw [back] at second
    exact ⟨afterCall, afterCopy, first, second, finalHeld⟩

end Discv5.SendWhoareyou.X86_64
