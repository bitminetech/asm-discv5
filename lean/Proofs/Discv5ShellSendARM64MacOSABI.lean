import Lean
import Proofs.Discv5ShellSendARM64MacOSScheduling

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ambientView (s : State) : State :=
  {s with
    pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty,
    sp := 0, vregs := VRegFile.empty, fpsr := 0, status := .Running}

structure Ambient (s t : State) : Prop where
  system : ambientView t = ambientView s
  platform : t.regs.read 18 = s.regs.read 18
  x25 : t.regs.read 25 = s.regs.read 25
  x26 : t.regs.read 26 = s.regs.read 26
  x27 : t.regs.read 27 = s.regs.read 27
  x28 : t.regs.read 28 = s.regs.read 28
  vector : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
    (t.vregs.read i).truncate 64 = (s.vregs.read i).truncate 64

theorem Ambient.same (s : State) : Ambient s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem Ambient.trans {s t u : State} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.system.trans a.system, b.platform.trans a.platform, b.x25.trans a.x25, b.x26.trans a.x26,
    b.x27.trans a.x27, b.x28.trans a.x28, fun i lo hi => (b.vector i lo hi).trans (a.vector i lo hi)⟩

theorem Volatile.ambient (abi : Volatile) (u : State) (value : Address) :
    Ambient u (abi.return value u) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i low high
  change (if 8 ≤ i.toNat ∧ i.toNat < 16 then
    (abi.simd i).extractLsb' 64 64 ++ (u.vregs.read i).truncate 64 else abi.simd i).truncate 64 = _
  rw [if_pos ⟨low, high⟩]
  exact BitVec.setWidth_append_eq_right

theorem sendAmbient (loader : Loader) (env : Environment) (u : State) :
    Ambient u (sendReturn loader env u) := by
  unfold sendReturn
  split
  · exact (env.sendClobber.ambient u (reply env.completion))
  · have a := env.sendClobber.ambient u (reply env.completion)
    exact ⟨a.system, a.platform, a.x25, a.x26, a.x27, a.x28, a.vector⟩

theorem bindAmbient (loader : Loader) (env : Environment) (base : Address) (name : Import) (u : State) :
    Ambient u (boundReturn base loader env name u) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i low high
  change (if i.toNat < 8 then u.vregs.read i
    else if i.toNat < 16 then (env.binderClobber.simd i).extractLsb' 64 64 ++ (u.vregs.read i).truncate 64
    else env.binderClobber.simd i).truncate 64 = _
  rw [if_neg (by omega), if_pos high]
  exact BitVec.setWidth_append_eq_right

def AmbientInstruction (ins : Instr) : Prop :=
  ∀ (p : Program) (u : State), Ambient u (p.evalInst ins u)



private theorem ambientPC (s : State) (value : Address) : Ambient s (s.setPC value) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem ambientAdvance (s : State) : Ambient s s.advancePC :=
  ambientPC s (s.pc + 4)

private theorem ambientMem (s : State) (value : Memory) : Ambient s (s.setMem value) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem ambientFlags (s : State) (value : PState) : Ambient s (s.setPState value) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem ambientStatus (s : State) (value : ExecStatus) : Ambient s (s.setStatus value) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

def keptRegister (r : Reg) : Bool :=
  match r with
  | .gpr n => n != 18 && n != 25 && n != 26 && n != 27 && n != 28
  | _ => true

private theorem ambientWrite64 (s : State) (r : Reg) (value : Address)
    (ordinary : keptRegister r = true) : Ambient s (s.writeReg64 r value) := by
  cases r with
  | sp | xzr => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | gpr i =>
    simp only [keptRegister, Bool.and_eq_true, bne_iff_ne] at ordinary
    obtain ⟨⟨⟨⟨h18, h25⟩, h26⟩, h27⟩, h28⟩ := ordinary
    by_cases ignored : i = 31#5
    · subst i
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      all_goals simp [State.writeReg64, RegFile.read, RegFile.write, ignored,
        Ne.symm h18, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28] <;>
        (intro eq; subst i; contradiction)

private theorem ambientWrite (s : State) (w : Width) (r : Reg) (value : Address)
    (ordinary : keptRegister r = true) : Ambient s (s.writeReg w r value) :=
  ambientWrite64 s r _ ordinary

open Lean Elab Tactic Meta in
elab "ambientStep" : tactic => withMainContext do
  let args := (← getMainTarget).getAppArgs
  if args.size != 2 then throwError "expected an Ambient goal"
  if args[0]! == args[1]! then
    evalTactic (← `(tactic| exact Ambient.same _))
    return
  match args[1]!.getAppFn.constName? with
  | some ``State.setPC => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientPC _ _)))
  | some ``State.advancePC => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientAdvance _)))
  | some ``State.setMem => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientMem _ _)))
  | some ``State.setPState => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientFlags _ _)))
  | some ``State.setStatus => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientStatus _ _)))
  | some ``State.writeReg64 => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientWrite64 _ _ _ (by decide))))
  | some ``State.writeReg => evalTactic (← `(tactic| refine Ambient.trans ?_ (ambientWrite _ _ _ _ (by decide))))
  | _ => evalTactic (← `(tactic| split))

private theorem callerAmbient (ins : Instr) (member : ins ∈ instructions) :
    AmbientInstruction ins := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro p s
    unfold Program.evalInst
    simp only [execInstWithSvc, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalShift, execMoveWide, evalAddrMode]
    repeat' ambientStep

private theorem loaderAmbient (ins : Instr) (member : ins ∈ loaderInstructions) :
    AmbientInstruction ins := by
  simp +ground only [loaderInstructions, stubInstructions, helperInstructions, commonInstructions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro p s
    unfold Program.evalInst
    simp only [execInstWithSvc, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalShift, execMoveWide, execDataProc1, evalAddrMode]
    repeat' ambientStep

private theorem childAmbient (ins : Instr) (member : ins ∈ (Discv5.ShellSockaddr.ARM64.instructions .macos)) :
    AmbientInstruction ins := by
  simp +ground only [Discv5.ShellSockaddr.ARM64.instructions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro p s
    unfold Program.evalInst
    simp only [execInstWithSvc, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalShift, execMoveWide, execDataProc1, evalAddrMode]
    repeat' ambientStep

private theorem childAmbientReplay {loader table socket act s u t events}
    (entry : Entry loader table socket act s) (stable : StableText s u)
    (execution : Discv5.ShellSockaddr.ARM64.Segment .macos (childBase s.pc) (childReturn s.pc) u events t)
    (authority : ∀ e ∈ events, Grant loader s act (.child e)) :
    StableText s t ∧ Ambient u t := by
  induction execution with
  | nil => exact ⟨stable, Ambient.same _⟩
  | @next current _ _ ins _ _ fetched rest ih =>
    let o := Discv5.ShellSockaddr.ARM64.observe ins current
    have granted : Grant loader s act (.child o) := authority _ List.mem_cons_self
    have inside := granted.1 0 (by decide)
    change (childCode s).Contains (o.pc + 0#64) at inside
    rw [BitVec.add_zero, childObservationPC] at inside
    obtain ⟨i, exactInstruction⟩ := childExact entry stable fetched inside
    have known : Discv5.ShellSend.ARM64.Windows.admits ins = true := exactInstruction.symm ▸ childAdmits i
    have nextStable := childText entry stable ins known granted
    have valid : i.val < (Discv5.ShellSockaddr.ARM64.instructions .macos).length := by
      have fit := i.isLt
      change i.val < 41 at fit ⊢
      exact fit
    have member : ins ∈ Discv5.ShellSockaddr.ARM64.instructions .macos := by
      rw [exactInstruction, getElem!_pos (Discv5.ShellSockaddr.ARM64.instructions .macos) i.val valid]
      exact List.getElem_mem valid
    obtain ⟨finalStable, suffix⟩ := ih nextStable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (childAmbient ins member _ _).trans suffix⟩

theorem replayAmbient {loader table socket act s u t events effects phase final}
    {env : Environment} (entry : Entry loader table socket act s) (stable : StableText s u)
    (run : Replay env loader s.pc (continuation s) phase u events effects final t)
    (authority : ∀ e ∈ events, Grant loader s act e) : StableText s t ∧ Ambient u t := by
  induction run with
  | done => exact ⟨stable, Ambient.same _⟩
  | @step _ _ current _ _ _ ins site _ _ position found rest ih =>
    have decoded := callerExact entry stable site position found
    have known := decoded.symm ▸ supportedCaller site
    have member : ins ∈ instructions := by
      have fits : site.val < instructions.length := site.isLt
      rw [decoded, getElem!_pos instructions site.val fits]
      exact List.getElem_mem fits
    obtain ⟨finalStable, suffix⟩ := ih (ordinaryText entry stable ins known (authority _ List.mem_cons_self))
      (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (callerAmbient ins member _ _).trans suffix⟩
  | @loaderStep _ _ current _ _ _ ins _ _ _ member inside found rest ih =>
    have exactInstruction := loaderMember entry stable member inside found
    obtain ⟨finalStable, suffix⟩ := ih
      (ordinaryText entry stable ins (loaderAdmits ins exactInstruction) (authority _ List.mem_cons_self))
      (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (loaderAmbient ins exactInstruction _ _).trans suffix⟩
  | @child _ _ _ _ _ childEvents later _ _ _ child rest ih =>
    have childAuthority : ∀ e ∈ childEvents, Grant loader s act (.child e) := by
      intro e seen
      exact authority _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, seen, rfl⟩))
    obtain ⟨nextStable, childPart⟩ := childAmbientReplay entry stable (completedToSegment child) childAuthority
    obtain ⟨finalStable, suffix⟩ := ih nextStable (fun e seen => authority e (List.mem_append_right _ seen))
    exact ⟨finalStable, childPart.trans suffix⟩
  | @bind _ _ _ _ _ _ name _ _ _ _ _ ih =>
    obtain ⟨finalStable, suffix⟩ := ih (bindText entry stable env name)
      (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (bindAmbient loader env _ name _).trans suffix⟩
  | @send _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨finalStable, suffix⟩ := ih (sendText entry stable env)
      (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (sendAmbient loader env _).trans suffix⟩
  | @errno _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨finalStable, suffix⟩ := ih stable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    exact ⟨finalStable, (env.errnoClobber.ambient _ _).trans suffix⟩

theorem returningABI {loader table socket act s t trace effects phase}
    {env : Environment} (entry : Entry loader table socket act s) (ready : env.Ready socket act)
    (run : Replay env loader s.pc (continuation s) .idle s trace effects phase t)
    (returned : t.pc = continuation s) :
    t.status = .Running ∧ t.sp = s.sp ∧ abiRegisters s t ∧ Ambient s t := by
  obtain ⟨event, facts, result, bound, canonical⟩ := returnedCanonical entry ready run returned
  have authorized : ∀ e ∈ trace, Grant loader s act e := by
    intro e seen
    rw [canonical] at seen
    exact expectedTraceGrant entry env.completion e seen
  exact ⟨facts.running, facts.sp, facts.saved, (replayAmbient entry (fun _ _ => rfl) run authorized).2⟩

end Discv5.ShellSend.ARM64.MacOS
