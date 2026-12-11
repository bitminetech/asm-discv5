import Proofs.Discv5ShellReceiveARM64LinuxPublicEndpoint

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
abbrev NativeClockCompletion := Discv5.ShellNow.ARM64.Linux.Completion

private theorem clock_memory_public {h : Address → Prop} {m n : Memory}
    (same : MemoryView h m n) (c : NativeClockCompletion) (p : Address) :
    MemoryView h (c.memory m p) (c.memory n p) := by
  cases reply : c.reply with
  | time sample =>
    simp only [Discv5.ShellNow.ARM64.Linux.Completion.memory, reply]
    exact (same.write64 _ _).write64 _ _
  | error errno positive bounded =>
    simp only [Discv5.ShellNow.ARM64.Linux.Completion.memory, reply]
    induction c.partialWrites generalizing m n with
    | nil => exact same
    | cons head rest ih =>
      simp only [List.foldl_cons]
      exact ih (same.write8 _ _ _ (Or.inl rfl))

private theorem clock_trap_public {h : Address → Prop} {s t : State}
    (same : PublicView h s t) (c : NativeClockCompletion) (base : Address) :
    PublicView h ((Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) s)
      ((Discv5.ShellNow.ARM64.Linux.program base c).evalInst (.system false 0) t) := by
  rw [clock_eval_eq, clock_eval_eq]
  have permission : t.mem.canWrite s.sp 16 = s.mem.canWrite s.sp 16 :=
    (same.2.allPerm _ _ _).symm
  rw [same.replace]
  unfold Discv5.ShellNow.ARM64.Linux.clockBoundary
  simp only [override_readReg64, override_mem, show (s.setMem t.mem).sp = s.sp from rfl, permission]
  by_cases allowed : s.readReg64 (.gpr 8) = 113#64 ∧ s.readReg64 .x0 = 1#64 ∧
      s.readReg64 .x1 = s.sp ∧ s.mem.canWrite s.sp 16 = true
  · rw [if_pos allowed, if_pos allowed]
    simp only [State.setMem, State.writeReg64, State.advancePC, PublicView]
    refine ⟨True.intro, ?_⟩
    change MemoryView h (c.memory s.mem s.sp) (c.memory t.mem s.sp)
    exact clock_memory_public same.2 c s.sp
  · rw [if_neg allowed, if_neg allowed]
    exact ⟨rfl, same.2⟩

private theorem clock_observation_public {h : Address → Prop} {s u : State}
    (same : PublicView h s u) (c : NativeClockCompletion) (ins : Instr) :
    Discv5.ShellNow.ARM64.Linux.observe c ins s = Discv5.ShellNow.ARM64.Linux.observe c ins u := by
  rw [same.replace]
  unfold Discv5.ShellNow.ARM64.Linux.observe
  split <;> simp only [override_pc, override_readReg64, override_addr]

private theorem clock_public_mirror {h : Address → Prop} {entry s t u : State}
    {trace : List Discv5.ShellNow.ARM64.Linux.Observation} {c : NativeClockCompletion}
    (checked : Discv5.ShellNow.ARM64.Linux.Entry entry)
    (run : Discv5.ShellNow.ARM64.Linux.Returned entry.pc (continuation entry) c s trace t)
    (loaded : Discv5.ShellNow.ARM64.Linux.ImageLoaded entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellNow.ARM64.Linux.Granted entry o)
    (code : Visible h entry.pc 68)
    (input : Visible h (Discv5.ShellNow.ARM64.Linux.buffer entry) 16)
    (same : PublicView h s u) :
    ∃ v, Discv5.ShellNow.ARM64.Linux.Returned entry.pc (continuation entry) c u trace v ∧
      PublicView h t v := by
  induction run generalizing u with
  | done atReturn => exact ⟨u, .done (same.pc.symm.trans atReturn), same⟩
  | @next current final ins rest live inside fetch steps ih =>
    let program := Discv5.ShellNow.ARM64.Linux.program entry.pc c
    have granted := safe (Discv5.ShellNow.ARM64.Linux.observe c ins current) (by simp)
    have kind := clock_site c checked.codeValid loaded fetch granted
    have visible : Visible h current.pc 4 := by
      rw [← clock_obs_pc c ins current]
      exact code.subspan granted.1
    have fetched := (same.2.fetch program visible).symm.trans fetch
    rw [same.pc] at fetched
    have next : PublicView h (program.evalInst ins current) (program.evalInst ins u) := by
      by_cases trap : ins = .system false 0
      · subst ins
        exact clock_trap_public same c entry.pc
      · exact supported_public program _ _ ins same (clock_ordinary kind trap)
          (fun a n read => input.subspan (granted.2.2.1 a n (clock_only_reads kind read)).1)
    obtain ⟨v, tail, after⟩ := ih (clock_image_step c checked loaded granted kind)
      (fun o member => safe o (by simp [member])) next
    refine ⟨v, ?_, after⟩
    rw [clock_observation_public same c ins]
    exact .next (by rw [same.replace]; exact live)
      (fun eq => inside (same.pc.trans eq)) fetched tail

theorem clock_public {h : Address → Prop} {s t u v : State}
    {trace other : List Discv5.ShellNow.ARM64.Linux.Observation} {c : NativeClockCompletion}
    (checked : Discv5.ShellNow.ARM64.Linux.Entry s)
    (left : Discv5.ShellNow.ARM64.Linux.Returned s.pc (continuation s) c s trace t)
    (right : Discv5.ShellNow.ARM64.Linux.Returned u.pc (continuation u) c u other v)
    (code : Visible h s.pc 68) (input : Visible h (Discv5.ShellNow.ARM64.Linux.buffer s) 16)
    (same : PublicView h s u) :
    trace = other ∧ PublicView h t v := by
  have safe := (ARM64.Linux.discv5_shell_now.equal.memorySafety c s t trace checked left).1
  obtain ⟨w, mirrored, after⟩ := clock_public_mirror checked left checked.imageLoaded safe code input same
  rw [← same.pc, ← same.link] at right
  obtain ⟨rfl, eq⟩ := mirrored.unique right
  exact ⟨eq, after⟩

end Discv5.ShellReceive.ARM64.Linux
