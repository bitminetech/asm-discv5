import ImportedProofs.Discv5ChallengeNew.X86_64.Spills

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

private theorem ordinary_platform (v : Cpu) (i : Instr)
    (allowed : NodeAdd.X86_64.platformOrdinary i.op = true) :
    platformState (step i v) = platformState v := by
  obtain ⟨fs, gs, df, _, xmm, mmx, mxcsr⟩ := NodeAdd.X86_64.step_platform v i allowed
  simp [platformState, fs, gs, df, xmm, mmx, mxcsr]

private theorem wrapper_platform {base stop : Val} {u t : Cpu} {events}
    (path : WrapperReplay base stop u events t) : platformState t = platformState u := by
  have words : ∀ off ∈ offsets, ((fetchAt off).map
      (fun i => NodeAdd.X86_64.platformOrdinary i.op)).getD false = true := by decide +kernel
  induction path with
  | nil => rfl
  | @step u t i data events _ _ _ _ fetched _ tail ih =>
    unfold fetch at fetched
    dsimp only at fetched
    split at fetched
    · rename_i member
      have decoded := (Option.filter_eq_some_iff.mp fetched).1
      have known := words _ member
      rw [decoded] at known
      exact ih.trans (ordinary_platform u i known)
    · contradiction

theorem NativeChunk.platform {s u t : Cpu} {sha d a chunk} (entry : Entry s sha d a)
    (path : NativeChunk s sha d a u chunk t) : platformState t = platformState u := by
  cases path with
  | wrapper run => exact wrapper_platform run.1
  | copy call run =>
    have kept := (_root_.X86_64.discv5_copy.equal.abi _ _ _ _ (copy_entry entry call) run).1
    have platform := congrArg platformState kept
    exact platform
  | draw call run =>
    exact (_root_.X86_64.discv5_random.equal.effects _ _ _ _ _ _ _ (random_entry entry call) run).2
  | find call run =>
    have abi := _root_.X86_64.discv5_node_find.equal.abi _ _ _ _ (find_entry entry call) run
    obtain ⟨_, _, _, _, _, _, _, _, _, df, xmm, mmx, mxcsr, fs, gs, _⟩ := abi
    simp [platformState, fs, gs, df, xmm, mmx, mxcsr]
  | store call _ run =>
    have eq := (_root_.X86_64.discv5_store_be.equal.abi _ _ _ _ (store_entry entry call) run).2.1
    simp only [StoreBE.X86_64.keptExtras, Prod.mk.injEq] at eq
    obtain ⟨fs, gs, xmm, mxcsr, mmx, df, _⟩ := eq
    simp [platformState, fs, gs, df, xmm, mmx, mxcsr]

theorem NativeChain.platform {s u t : Cpu} {sha d a trace} (entry : Entry s sha d a)
    (path : NativeChain s sha d a u trace t) : platformState t = platformState u := by
  induction path with
  | done => rfl
  | next chunk _ ih => exact ih.trans (chunk.platform entry)

theorem Execution.restore_regs {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) :
    ∀ i : Fin 6, t.regs.get (pushedRegister i) = s.regs.get (pushedRegister i) := by
  let popped := executeLinear restore run.stored
  have finish := restore_state run.stored run.storePlacement.live
  have stack : popped.regs.rsp = s.regs.rsp := by
    have place := finish.2.2.2.1
    change popped.regs.rsp = run.stored.regs.rsp + 56#64 at place
    rw [place, run.storedStack]
    bv_omega
  have link : popped.mem.readSize .q popped.regs.rsp = continuation s := by
    rw [stack]
    have memory : popped.mem = run.stored.mem := finish.2.2.1
    rw [memory]
    exact run.storePlacement.frame.returnWord entry
  have returned := step_return popped finish.2.1 (link.symm ▸ entry.returnCanonical)
  rw [run.finish, show executeLinear restore run.stored = popped from rfl, returned]
  intro i
  have word := run.saved_spill entry i
  have sp : run.stored.regs.get .rsp = s.regs.rsp - 56#64 := run.storedStack
  have bound := i.isLt
  interval_cases k : i.val
  · have index : i = ⟨0, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.2.2.2.2.2, sp]
    convert word using 2
    simp [spill]
    bv_omega
  · have index : i = ⟨1, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.2.2.2.2.1, sp]
    convert word using 2
    simp [spill]
    bv_omega
  · have index : i = ⟨2, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.2.2.2.1, sp]
    convert word using 2
    simp [spill]
    bv_omega
  · have index : i = ⟨3, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.2.2.1, sp]
    convert word using 2
    simp [spill]
    bv_omega
  · have index : i = ⟨4, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.2.1, sp]
    convert word using 2
    simp [spill]
    bv_omega
  · have index : i = ⟨5, by decide⟩ := Fin.ext k
    subst i
    simp only [pushedRegister] at word ⊢
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    dsimp only [popped]
    rw [finish.2.2.2.2.2.1, sp]
    convert word using 2
    simp [spill]
    bv_omega

end Discv5.ChallengeNew.X86_64
