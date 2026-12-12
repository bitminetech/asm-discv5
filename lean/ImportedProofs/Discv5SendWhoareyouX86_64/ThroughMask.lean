import ImportedProofs.Discv5SendWhoareyouX86_64.SpillFrame

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside)

structure ThroughMask (p : Program) (s : Cpu) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (challenge : Challenge) where
  header : HeaderPrefix p s scope env tick challenge
  postHeader : Mem
  postHeaderCall : Mem
  postCopy : Mem
  mid : Mem
  afterCall : Mem
  child : WrapperInvocation p.ctr
  layout : MaskLayout s child.cpu
  input : MaskInput child challenge
  continuation : child.cpu.mem.readSize .q (child.cpu.regs.get .rsp) = Callee.ctr.resume p.base
  result : Cpu
  trace : List Event
  budget : trace.length ≤ 40 + expandBudget + (26 + (229 + encrypt4Budget))
  ownership : ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)
  images : Images p result
  live : result.ms = none
  ret : result.rip = Callee.ctr.resume p.base
  saved : SavedArguments s result
  forward : result.flags.df = false
  platform : PlatformEffects s result
  spills : Spills s result.mem
  encoded : EncodedByteList (byteView result.mem) (maskBuffer s).base (maskedList challenge)
  shared : ∀ x, scope.shared x → result.mem.read x = s.mem.read x
  frame : ∀ x, scope.protected x → ¬preSendWrites s x → result.mem.read x = s.mem.read x
  headerPath : Scheduled p.base p.words env tick s (scalarEvents Fragment.header.instructions s)
    {Fragment.header.run s with mem := postHeader}
  firstCall : Scheduled p.base p.words env (tick + (scalarEvents Fragment.header.instructions s).length)
    {Fragment.header.run s with mem := postHeader}
    [CallEvent .copyHeader p.base p.copy p.ctr p.send (Fragment.header.run s)]
    {called (Fragment.header.run s) p.copy with mem := postHeaderCall}
  copyPath : CopySchedule.Scheduled p.copy (Callee.copyHeader.resume p.base) env
    (tick + (scalarEvents Fragment.header.instructions s).length + 1)
    {called (Fragment.header.run s) p.copy with mem := postHeaderCall} header.copied.observations
    {header.copied.result with mem := postCopy}
  maskPath : Scheduled p.base p.words env
    (tick + (scalarEvents Fragment.header.instructions s).length + 1 + header.copied.observations.length)
    {header.copied.result with mem := postCopy} (scalarEvents Fragment.mask.instructions header.copied.result)
    {Fragment.mask.run header.copied.result with mem := mid}
  maskCall : Scheduled p.base p.words env
    (tick + (scalarEvents Fragment.header.instructions s).length + 1 + header.copied.observations.length +
      (scalarEvents Fragment.mask.instructions header.copied.result).length)
    {Fragment.mask.run header.copied.result with mem := mid}
    [CallEvent .ctr p.base p.copy p.ctr p.send (Fragment.mask.run header.copied.result)]
    {called (Fragment.mask.run header.copied.result) p.ctr with mem := afterCall}
  childCpu : child.cpu = {called (Fragment.mask.run header.copied.result) p.ctr with mem := afterCall}
  ctr : ∃ childEnv : child.Environment,
    let start := tick + (scalarEvents Fragment.header.instructions s).length + 1 + header.copied.observations.length +
      (scalarEvents Fragment.mask.instructions header.copied.result).length + 1
    (∀ i state, childEnv.memory i state = env.memory (start + i) state) ∧
    (∀ i state, childEnv.event i state = env.event (start + i) state) ∧
    CtrScheduledRun p.ctr child.authority childEnv 0 child.cpu trace result

def ThroughMask.nextTick {p : Program} {s : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {challenge : Challenge} (run : ThroughMask p s scope env tick challenge) : Nat :=
  tick + (scalarEvents Fragment.header.instructions s).length + 1 + run.header.copied.observations.length +
    (scalarEvents Fragment.mask.instructions run.header.copied.result).length + 1 + run.trace.length

set_option maxHeartbeats 5000000 in
theorem Entry.through_mask {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat) :
    Nonempty (ThroughMask p s (p.scope s actual) env tick challenge) := by
  obtain ⟨hdr⟩ := entry.header_prefix env tick
  obtain ⟨postHeader, postHeaderCall, postCopy, headerPath, firstCall, copyPath, held⟩ :=
    hdr.scheduled s.mem (fun _ _ => rfl)
  let t := tick + (scalarEvents Fragment.header.instructions s).length + 1 + hdr.copied.observations.length
  let start := t + (scalarEvents Fragment.mask.instructions hdr.copied.result).length + 1
  obtain ⟨mid, afterCall, child, maskPath, maskCall, childCpu, scope, layout, input, childImages, back,
      childShared, childFrame⟩ := entry.mask_follow hdr t postCopy held
  obtain ⟨out, trace, path, limited, result, outImages, encoded, effects, fixed, accesses⟩ :=
    entry.mask_execute env start child scope layout input childImages
  have entered := hdr.saved.fragment .mask hdr.copied.live (.inl rfl)
  have keep (r : GPR) (h : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR)) :
      out.regs.get r = (Fragment.mask.run hdr.copied.result).regs.get r := by
    have callsEqual : child.cpu.regs.get r = (Fragment.mask.run hdr.copied.result).regs.get r := by
      rw [childCpu]
      have diff : r ≠ .rsp := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact Regs.get_set_ne _ _ _ _ (Ne.symm diff)
    apply Eq.trans _ callsEqual
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact result.saved 0
    · exact result.saved 1
    · exact result.saved 2
    · exact result.saved 3
    · exact result.saved 4
    · exact result.saved 5
  have stack : out.regs.rsp = (Fragment.mask.run hdr.copied.result).regs.rsp := by
    have stack := result.stack
    rw [childCpu] at stack
    exact stack.trans (BitVec.sub_add_cancel _ _)
  have clear : out.flags.df = false :=
    effects.1.trans ((show child.cpu.flags.df = (Fragment.mask.run hdr.copied.result).flags.df by rw [childCpu]; rfl).trans
      ((middle_df .mask hdr.copied.result hdr.copied.live (.inl rfl)).trans hdr.forward))
  have fullFixed (x : Val) (hit : (p.scope s actual).protected x) (outside : ¬preSendWrites s x) :
      out.mem.read x = s.mem.read x := by
    have outOfCall : ¬(regionSlice (privateStack s) 1424 8).Contains x := fun h =>
      outside (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) x h))
    have outOfMask : ¬child.scope.exclusive x := by
      rw [scope]
      exact fun w => outside (entry.mask_footprint layout w)
    obtain ⟨initialArgs, initialLayout⟩ := header_call s entry.running p.copy
    exact (fixed x hit outOfMask).trans ((childFrame x hit outOfCall).trans
      ((entry.preSend_copy_frame hdr.copied initialLayout (.inl rfl) initialArgs.sp x outside).trans
        (entry.header_footprint x outside)))
  have shared (x : Val) (hit : (p.scope s actual).shared x) : out.mem.read x = s.mem.read x := by
    have noWrite : ¬child.scope.exclusive x := by
      rw [scope]
      have transport := (borrow_mask (base := p.base) (copy := p.copy) (send := p.send)
        (ctr := p.ctr) (capacity := actual) layout entry.stack entry.scratch entry.challenge.valid).2
      exact fun h => entry.noAlias x hit (transport x h)
    exact (fixed x (.inl hit) noWrite).trans (childShared x hit)
  have spills : Spills s out.mem := by
    obtain ⟨firstArgs, firstLayout⟩ := header_call s entry.running p.copy
    have firstSpill := entry.copy_spills hdr.copied firstLayout (.inl rfl) firstArgs.sp entry.header_spills
    apply entry.spill_words firstSpill
    intro x owns
    have protectedByte : (p.scope s actual).protected x := .inr (.inl (entry.spill_inside x owns))
    have noMask : ¬child.scope.exclusive x := by
      rw [scope]
      exact entry.mask_spill_separate layout x owns
    have noCall : ¬(regionSlice (privateStack s) 1424 8).Contains x := fun callByte =>
      entry.spill_separate 1424 8 (by decide) x ⟨callByte, owns⟩
    exact (fixed x protectedByte noMask).trans (childFrame x protectedByte noCall)
  have ret : out.rip = Callee.ctr.resume p.base := result.returns.trans back
  have initialPath : Scheduled p.base p.words env tick s (scalarEvents Fragment.header.instructions s)
      {Fragment.header.run s with mem := postHeader} := by
    cases s
    exact headerPath
  have budget := limited
  unfold WrapperInvocation.bound at budget
  rw [input.input, header_count, show (47 + 63) / 64 = 1 by decide, Nat.mul_one] at budget
  have transport := borrow_mask (base := p.base) (copy := p.copy) (send := p.send)
    (ctr := p.ctr) (capacity := actual) layout entry.stack entry.scratch entry.challenge.valid
  have ownership e (hit : e ∈ trace) : CallAccess (p.scope s actual) (ReportedAccess e.1 e.2.1 e.2.2) := by
    have granted := accesses e hit
    rw [scope] at granted
    exact ⟨fun x h => transport.1 x (granted.1 x h), fun x h => transport.2 x (granted.2.1 x h),
      fun _ h => h, fun _ h => h⟩
  have childPlatform : PlatformEffects (Fragment.mask.run hdr.copied.result) child.cpu := by
    rw [childCpu]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have platform := (((Fragment.platform .header s entry.running (by intro h; contradiction)).chain
    hdr.copied.platform).chain ((Fragment.platform .mask hdr.copied.result hdr.copied.live
      (by intro h; contradiction)).chain childPlatform)).chain effects
  exact ⟨⟨hdr, postHeader, postHeaderCall, postCopy, mid, afterCall, child, layout, input, back, out, trace, budget, ownership, outImages,
    result.live, ret, entered.preserve stack keep, clear, platform, spills, encoded, shared, fullFixed, initialPath,
    firstCall, copyPath, maskPath, maskCall, childCpu, path⟩⟩

end Discv5.SendWhoareyou.X86_64
