import ImportedProofs.Discv5ChallengeNew.X86_64.NativeCalls

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

private theorem resumeStack {s u t : Cpu} (sp : u.regs.rsp = (callSlot s).base)
    (abi : t.regs.rsp = u.regs.rsp + 8#64) :
    t.regs.rsp = s.regs.rsp - 56#64 := by
  rw [abi, sp]
  unfold callSlot
  dsimp only
  bv_omega

theorem copy_finishes {s u : Cpu} {sha d a} {site : CopySite}
    (entry : Entry s sha d a) (call : CopyCall site s u) :
    ∃ t trace, Copy.X86_64.Completed u t trace ∧
      WrapperPlacement (s := s) sha t site.resume ∧
      t.regs.rsp = s.regs.rsp - 56#64 ∧ Copy.X86_64.kept t = Copy.X86_64.kept u := by
  let eq := _root_.X86_64.discv5_copy.equal
  have admitted := copy_entry entry call
  obtain ⟨t, trace, run, live, _⟩ := (eq.termination _ _ admitted).1
  obtain ⟨kept, sp, returned⟩ := eq.abi _ _ _ _ admitted run
  have df := congrArg (fun c : Cpu => c.flags.df) kept
  exact ⟨t, trace, run, ⟨returned.trans call.link, live, df.trans call.forward,
    (copy_result entry call run).1⟩, resumeStack call.sp sp, kept⟩

theorem random_finishes {s u : Cpu} {sha d a} {site : DrawSite}
    (entry : Entry s sha d a) (call : RandomCall site s u) :
    ∃ t trace, Random.X86_64.Completed (randomBase s.rip) sha d a u t trace ∧
      WrapperPlacement (s := s) sha t site.resume ∧
      t.regs.rsp = s.regs.rsp - 56#64 ∧ Random.X86_64.ABI u t ∧
      platformState t = platformState u := by
  let eq := _root_.X86_64.discv5_random.equal
  have admitted := random_entry entry call
  obtain ⟨t, trace, run, abi⟩ := eq.termination.1 _ _ _ _ _ admitted
  have effects := (eq.effects _ _ _ _ _ _ _ admitted run).2
  have forward : t.flags.df = u.flags.df := by
    have projections := congrArg (fun x => x) effects
    simpa [platformState] using (show t.flags.df = u.flags.df from by
      simp only [platformState, Prod.mk.injEq] at projections
      tauto)
  exact ⟨t, trace, run, ⟨abi.2.1.trans call.link, abi.1, forward.trans call.forward,
    (random_result entry call run).1⟩, resumeStack call.sp abi.2.2.1, abi, effects⟩

theorem find_finishes {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : FindCall s u) :
    ∃ t trace, NodeFind.X86_64.Completed u t trace ∧
      WrapperPlacement (s := s) sha t 183 ∧
      t.regs.rsp = s.regs.rsp - 56#64 ∧ NodeFind.X86_64.ABI u t := by
  let eq := _root_.X86_64.discv5_node_find.equal
  have admitted := find_entry entry call
  obtain ⟨t, trace, run, _⟩ := eq.termination _ _ admitted
  have abi := eq.abi _ _ _ _ admitted run
  rcases abi with ⟨pc, sp, bx, bp, r12, r13, r14, r15, live, df, rest⟩
  exact ⟨t, trace, run, ⟨pc.trans call.link, live.trans call.live, df.trans call.forward,
    (find_result entry call run).1⟩, resumeStack call.sp sp,
    pc, sp, bx, bp, r12, r13, r14, r15, live, df, rest⟩

theorem store_finishes {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : StoreCall s u) (forward : u.flags.df = false) :
    ∃ t trace, StoreBE.X86_64.Call (storeBase s.rip) u t trace ∧
      WrapperPlacement (s := s) sha t 209 ∧
      t.regs.rsp = s.regs.rsp - 56#64 ∧
      StoreBE.X86_64.keptRegs t.regs = StoreBE.X86_64.keptRegs u.regs ∧
      StoreBE.X86_64.keptExtras t = StoreBE.X86_64.keptExtras u := by
  let eq := _root_.X86_64.discv5_store_be.equal
  have admitted := store_entry entry call
  obtain ⟨t, trace, run, _⟩ := (eq.termination _ _ admitted).1
  have live := ((eq.termination _ _ admitted).2 _ _ run).2.2
  obtain ⟨kept, extras, sp, returned⟩ := eq.abi _ _ _ _ admitted run
  have df : t.flags.df = u.flags.df := by
    simp only [StoreBE.X86_64.keptExtras, Prod.mk.injEq] at extras
    tauto
  exact ⟨t, trace, run, ⟨returned.trans call.link, live, df.trans forward,
    (store_result entry call run).1⟩, resumeStack call.sp sp, kept, extras⟩

end Discv5.ChallengeNew.X86_64
