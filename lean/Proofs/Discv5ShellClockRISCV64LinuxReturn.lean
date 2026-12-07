import Proofs.Discv5ShellClockRISCV64LinuxSpill
import Proofs.Discv5ShellClockRISCV64LinuxBody

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

private theorem spilledNZ : ∀ i : Fin 7, spilled i ≠ .zero := by decide +kernel
private theorem noStack : ∀ i : Fin 7, spilled i ≠ .stack := by decide +kernel
private theorem noResult : ∀ i : Fin 7, spilled i ≠ .a0 := by decide +kernel
private theorem spillIndex : ∀ i j : Fin 7, spilled i = spilled j → i = j := by decide +kernel

theorem reloadEvent (base stack out : Address) (s : Machine) (i : Fin 7)
    (stackReg : GPR.stack.read s = some (frame stack).base) :
    .user (observed base (reloadSlot i.val (by omega)) s) =
      publicEvent base stack out (reloadSlot i.val (by omega)) := by
  have eq : sp s = (frame stack).base := by
    change s.regs.get? .x2 = _ at stackReg
    simp [sp, stackReg]
  simp only [publicEvent, observed, eq, observedFrom, reloadShape]

def epilogueReloadTrace (initial : Machine) (n : Nat) (fits : n ≤ 7) : List Observation :=
  (List.finRange n).map (fun i => publicEvent (pc initial) (sp initial) (destination initial)
    (reloadSlot i.val (by have := i.isLt; omega)))

theorem reload_one {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (i : Fin 7) (rf : Registers)
    (live : Stable p (pc initial) initial s)
    (here : s.regs.get? .PC = some (sitePC (pc initial) (reloadSlot i.val (by omega))))
    (stack : GPR.stack.read s = some (frame (sp initial)).base)
    (saved : Saved p initial s rf 7) :
    ∃ t,
      Stable p (pc initial) initial t ∧
      t.regs.get? .PC = some (sitePC (pc initial) (reloadSlot (i.val + 1) i.isLt)) ∧
      (spilled i).read t = some (rf (spilled i)) ∧
      (∀ r, spilled i ≠ r → r.read t = r.read s) ∧ t.mem = s.mem ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s [publicEvent (pc initial) (sp initial) (destination initial) (reloadSlot i.val (by omega))] t := by
  let idx := reloadSlot i.val (by omega)
  let next := reloadSlot (i.val+1) i.isLt
  let before := put s .nextPC (straight (pc initial) idx)
  let imm := BitVec.ofNat 12 (spillOffset i)
  have native : (frame (sp initial)).base + imm.signExtend 64 = spillAddress initial i := by
    rw [show imm.signExtend 64 = BitVec.ofNat 64 (spillOffset i) from spillImmediate i]
    rfl
  have ⟨loan, align⟩ := spillLoan e i
  have ready := live.trans (putStable s .nextPC (straight (pc initial) idx) rfl)
  have reading := run_load e ready (spilled i) (frame (sp initial)).base imm
    ((GPR.read_nextPC s .stack _).trans stack) (native ▸ loan) (native ▸ align)
  have readback : mappedBytes (dataView p before) ((frame (sp initial)).base + imm.signExtend 64) 8 =
      rf (spilled i) := by
    rw [native]
    exact saved i i.isLt
  have effect : (executeScalar (siteAt idx).scalar).run before =
      .ok (.Retire_Success ()) ((spilled i).write before (rf (spilled i))) := by
    rw [reloadShape, ← readback]
    exact reading
  have plain : idx ≠ nestedSlot ∧ idx ≠ syscallSlot := by
    constructor <;> intro h <;> have := congrArg Fin.val h <;> simp [idx, reloadSlot, nestedSlot, syscallSlot] at this <;> omega
  obtain ⟨stable, pcNext, mem, replay⟩ := reg_at e clock random idx next plain live here
    (reloadNext (pc initial) i) (spilled i) (rf (spilled i)) effect
  refine ⟨_, stable, pcNext, read_registerStep_own _ _ _ _ _ _ (spilledNZ i),
    fun r neq => read_registerStep _ _ _ _ _ _ _ neq, mem, ?_⟩
  have observation := reloadEvent (pc initial) (sp initial) (destination initial) s i stack
  change Replay p clock random (pc initial) (destination initial) (link initial) s
    [Observation.user (observed (pc initial) (reloadSlot i.val (by omega)) s)] _ at replay
  rw [observation] at replay
  exact replay

theorem reload_all {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (rf : Registers)
    (live : Stable p (pc initial) initial s)
    (here : s.regs.get? .PC = some (sitePC (pc initial) (reloadSlot 0 (by decide))))
    (stack : GPR.stack.read s = some (frame (sp initial)).base)
    (saved : Saved p initial s rf 7) :
    ∀ n (fits : n ≤ 7), ∃ t, Stable p (pc initial) initial t ∧
      t.regs.get? .PC = some (sitePC (pc initial) (reloadSlot n fits)) ∧
      (∀ i : Fin 7, i.val < n → (spilled i).read t = some (rf (spilled i))) ∧
      GPR.stack.read t = some (frame (sp initial)).base ∧ GPR.a0.read t = GPR.a0.read s ∧
      t.mem = s.mem ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s (epilogueReloadTrace initial n fits) t := by
  intro n fits
  induction n with
  | zero => exact ⟨s, live, here, fun _ impossible => by omega, stack, rfl, rfl, .done _⟩
  | succ n ih =>
    obtain ⟨mid, stage, hereMid, kept, stackMid, result, sameMem, path⟩ := ih (by omega)
    let i : Fin 7 := ⟨n, fits⟩
    have still : Saved p initial mid rf 7 := by
      intro j seen
      unfold dataView
      rw [sameMem]
      exact saved j seen
    obtain ⟨out, stable, next, restored, preserve, memory, step⟩ :=
      reload_one e clock random i rf stage hereMid stackMid still
    refine ⟨out, stable, next, ?_, (preserve .stack (noStack i)).trans stackMid,
      (preserve .a0 (noResult i)).trans result, memory.trans sameMem,
      ?_⟩
    case refine_2 =>
      simpa only [epilogueReloadTrace, List.finRange_succ_last, List.map_append, List.map_map,
        List.map_singleton, Function.comp_def, Fin.val_castSucc, Fin.val_last] using path.append step
    intro j earlier
    by_cases same : i = j
    · exact same ▸ restored
    · have separator : spilled i ≠ spilled j := fun eq => same (spillIndex i j eq)
      have different : n ≠ j.val := fun eq => same (Fin.ext eq)
      exact (preserve (spilled j) separator).trans (kept j (by omega))

def epilogueTrace (s : Machine) : List Observation :=
  let event := publicEvent (pc s) (sp s) (destination s)
  [event 21] ++ epilogueReloadTrace s 7 (by decide) ++ [event 29, event 30]

theorem run_return {p : Placement} {initial s : Machine} (e : Entry p initial)
    (clock : ClockCompletion) (random : RandomReply) (rf : Registers) (known : agrees initial rf)
    (live : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) 21))
    (stack : GPR.stack.read s = some (frame (sp initial)).base)
    (status : Address) (statusReg : GPR.s2.read s = some status) (saved : Saved p initial s rf 7) :
    ∃ t trace, t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some status ∧
      Kept initial t ∧ Restored initial t ∧ t.mem = s.mem ∧ trace = epilogueTrace initial ∧
      Replay p clock random (pc initial) (destination initial) (link initial) s trace t := by
  let base := pc initial
  obtain ⟨at22, pc22, mem22, step21⟩ := reg_at e clock random 21 22 (by decide) live here
    (straight_to _ _ _ rfl) .a0 status (run_mv _ .a0 .s2 _ ((GPR.read_nextPC s .s2 _).trans statusReg))
  let s22 := registerStep base 21 22 .a0 status s
  have stack22 : GPR.stack.read s22 = some (frame (sp initial)).base :=
    (read_registerStep _ _ _ _ _ _ _ (by decide : GPR.a0 ≠ .stack)).trans stack
  have status22 : GPR.a0.read s22 = some status := read_registerStep_own _ _ _ _ _ _ (by decide)
  have saved22 : Saved p initial s22 rf 7 := by
    intro i seen
    unfold dataView
    have sameMem : s22.mem = s.mem := mem22
    rw [sameMem]
    exact saved i seen
  obtain ⟨s29, at29, pc29, restored, stack29, value29, mem29, reloadTrace⟩ :=
    reload_all e clock random rf at22 pc22 stack22 saved22 7 (by decide)
  have stackValue : (frame (sp initial)).base + 64#64 = sp initial := by
    simp [frame, BitVec.sub_add_cancel]
  have effect := run_add (put s29 .nextPC (straight base 29)) .stack .stack (frame (sp initial)).base 64
    ((GPR.read_nextPC s29 .stack _).trans stack29)
  have actualEffect : (executeScalar (siteAt 29).scalar).run (put s29 .nextPC (straight base 29)) =
      .ok (.Retire_Success ()) (GPR.stack.write (put s29 .nextPC (straight base 29)) (sp initial)) := by
    change _ = _
    exact stackValue ▸ effect
  obtain ⟨at30, pc30, mem30, step29⟩ := reg_at e clock random 29 30 (by decide) at29 pc29
    (straight_to _ _ _ rfl) .stack (sp initial) actualEffect
  let s30 := registerStep base 29 30 .stack (sp initial) s29
  let stage := put s30 .nextPC (straight base 30)
  have oldLink : rf .ra = link initial := by
    have h : initial.regs.get? .x1 = some (rf .ra) := known .ra
    simp [link, h]
  have linkStage : stage.regs.get? .x1 = some (link initial) := by
    have restoredRA : GPR.ra.read s29 = some (rf .ra) := restored 0 (by decide)
    exact (GPR.read_nextPC s30 .ra _).trans
      ((read_registerStep _ _ _ _ _ _ _ (by decide : GPR.stack ≠ .ra)).trans (oldLink ▸ restoredRA))
  have intra := at30.trans (putStable s30 .nextPC (straight base 30) rfl)
  have enabled := e.boundary.profile stage intra.1
  have jump := run_link_return stage (link initial) (straight base 30) linkStage (read_put _ _ _)
    e.returnAligned enabled.1 enabled.2.1
  let final := put (put stage .nextPC (link initial)) .PC (link initial)
  have returned := plain_at e clock random 30 (by decide) at30 pc30 (link initial) jump (read_put _ _ _)
  have stable := (intra.trans (putStable stage .nextPC (link initial) rfl)).trans
    (putStable _ .PC (link initial) rfl)
  have back (i : Fin 7) : (spilled i).read final = (spilled i).read initial := by
    unfold final stage
    rw [GPR.read_PC, GPR.read_nextPC, GPR.read_nextPC,
      read_registerStep _ _ _ _ _ _ _ (Ne.symm (noStack i)), restored i i.isLt]
    exact (known (spilled i)).symm
  have finalSP : final.regs.get? .x2 = initial.regs.get? .x2 := by
    change GPR.stack.read final = GPR.stack.read initial
    unfold final stage
    rw [GPR.read_PC, GPR.read_nextPC, GPR.read_nextPC, read_registerStep_own _ _ _ _ _ _ (by decide)]
    show some (sp initial) = initial.regs.get? .x2
    have h : initial.regs.get? .x2 = some (rf .stack) := known .stack
    simp [sp, h]
  have finalResult : final.regs.get? .x10 = some status := by
    change GPR.a0.read final = some status
    unfold final stage
    rw [GPR.read_PC, GPR.read_nextPC, GPR.read_nextPC,
      read_registerStep _ _ _ _ _ _ _ (by decide : GPR.stack ≠ .a0)]
    exact value29.trans status22
  refine ⟨final, _, read_put _ _ _, finalResult, stable.1.1,
    ⟨back 0, finalSP, back 1, back 2, back 3, back 4, back 5, back 6⟩,
    mem30.trans (mem29.trans mem22), ?_,
    step21.append (reloadTrace.append (step29.append returned))⟩
  unfold epilogueTrace
  rw [plainEvent _ (sp initial) (destination initial) _ 21 (by decide),
    plainEvent _ (sp initial) (destination initial) _ 29 (by decide),
    plainEvent _ (sp initial) (destination initial) _ 30 (by decide)]
  simp only [List.append_assoc, List.singleton_append]
  rfl

end Discv5.ShellClock.RISCV64.Linux
