import ImportedProofs.Discv5SendWhoareyouX86_64.MaskEntry
import X86.Effects

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Reseed.X86_64 (WrapperInstruction wrapperAccesses wrapper_effect)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

theorem mask_step_memory (op : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (known : CtrLocalForm op) (live : s.ms = none) (seen : ctrAccesses s op = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step op s).mem = effect.apply s.mem ∧
      X86.step op {s with mem := m} = {X86.step op s with mem := effect.apply m} := by
  cases known with
  | scalar shape => exact scalar_memory_effect op s m data shape (ctr_scalar_accesses shape ▸ seen) reads
  | call displacement shape =>
    subst op
    exact wrapper_effect (.inr ⟨displacement, rfl⟩) live seen reads
  | select form =>
    subst op
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | lastRound form =>
    subst op
    rw [step_setcc_reg .ne .rdx live, step_setcc_reg .ne .rdx (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | complement r form =>
    subst op
    rw [step_not_reg .q r live, step_not_reg .q r (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩

theorem mask_memory_effect (op : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (known : CtrLocalForm op) (live : s.ms = none) (seen : ctrAccesses s op = some data) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step op {s with mem := m}).mem = effect.apply m := by
  have current : ctrAccesses {s with mem := m} op = some data := (ctr_accesses_overlay s m op).trans seen
  obtain ⟨effect, touched, frame, _⟩ := mask_step_memory op {s with mem := m} m data known live
    current (fun _ _ => rfl)
  exact ⟨effect, touched, frame⟩

theorem mask_preserves_borrow {base : Val} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : CtrScheduledRun base a env tick s events out)
    (access : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    {heldBytes : Val → Prop}
    (preserves : ∀ index cpu p, heldBytes p → (env.memory index cpu).read p = cpu.mem.read p) :
    ∀ p, heldBytes p → ¬scope.exclusive p → out.mem.read p = s.mem.read p := by
  induction run with
  | nil => exact fun _ _ _ => rfl
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    intro p held readonly
    obtain ⟨effect, modifies, applied⟩ := mask_memory_effect op s (env.memory tick s) data form live seen
    have current := access _ List.mem_cons_self
    have untouched (hit : effect.touches p) : False := readonly (current.2.1 p (modifies p hit))
    have final := ih (fun e member => access e (.tail _ member)) p held readonly
    rw [applied, effect.frame _ _ untouched] at final
    exact final.trans (preserves tick s p held)

set_option linter.unusedSimpArgs false in
theorem ctr_platform_step (op : Instr) (s : Cpu) (known : CtrLocalForm op) (live : s.ms = none) :
    PlatformEffects s (X86.step op s) := by
  cases known with
  | scalar leaf =>
    obtain ⟨form, supported⟩ := leaf
    obtain ⟨op, width⟩ := op
    change op = form.op at supported
    subst op
    cases form
    case' bin kind sz dst src => cases kind
    case' count increment sz dst => cases increment
    all_goals
      simp [ScalarForm.op, X86.step, Cpu.stopped, live, PlatformEffects, Cpu.setRip, Cpu.halt,
        Cpu.push, Cpu.setRipChecked, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Oracle.draw, Cpu.writeMem,
        Cpu.writeOperand, Flags.add, Flags.sub, Flags.logic, Flags.inc, Flags.dec] <;>
        repeat' first | rfl | split | constructor
  | call displacement shape =>
    subst op
    simp [X86.step, Cpu.stopped, live, PlatformEffects, Cpu.setRip, Cpu.halt, Cpu.push,
      Cpu.setReg, Cpu.writeMem]
    split <;> simp_all
  | select shape =>
    subst op
    simp [X86.step, Cpu.stopped, live, PlatformEffects, Cpu.setRip, Cpu.setReg]
  | lastRound shape =>
    subst op
    rw [step_setcc_reg .ne .rdx (by exact live)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | complement r shape =>
    subst op
    rw [step_not_reg .q r (by exact live)]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem mask_platform_effects {base : Val} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : CtrScheduledRun base a env tick s events out) : PlatformEffects s out := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    obtain ⟨df, fs, gs, bits⟩ := ctr_platform_step op {s with mem := env.memory tick s} form live
    exact ⟨ih.1.trans df, ih.2.1.trans fs, ih.2.2.1.trans gs, ih.2.2.2.trans bits⟩

theorem mask_stage {base copy ctr send cryptoBase : Val} {edges : CallWords}
    {before : Cpu} {challenge : Challenge}
    (entered : CallEntry .ctr base copy ctr send edges before)
    (child : WrapperInvocation cryptoBase) (atCall : child.cpu = called before ctr)
    (input : MaskInput child challenge) {scope : BorrowScope} (env : Environment scope) (tick : Nat)
    (shared : ∀ p, child.scope.protected p → scope.protected p)
    (exclusive : ∀ p, child.scope.exclusive p → scope.exclusive p) :
    ∃ out trace,
      Retires base edges before [CallEvent .ctr base copy ctr send before] child.cpu ∧
      (∃ childEnv : child.Environment,
        (∀ i state, childEnv.memory i state = env.memory (tick + i) state) ∧
        (∀ i state, childEnv.event i state = env.event (tick + i) state) ∧
        CtrScheduledRun cryptoBase child.authority childEnv 0 child.cpu trace out) ∧
      trace.length ≤ child.bound ∧ out.ms = none ∧ out.rip = Callee.ctr.resume base ∧
      out.regs.rsp = before.regs.rsp ∧ EncodedByteList (byteView out.mem) (child.cpu.regs.get .rcx) (maskedList challenge) ∧
      PlatformEffects child.cpu out ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), out.regs.get r = before.regs.get r) ∧
      (∀ p, scope.protected p → ¬child.scope.exclusive p → out.mem.read p = child.cpu.mem.read p) ∧
      ∀ e ∈ trace, CallAccess child.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  let childEnv : child.Environment := {
    memory := fun i s => env.memory (tick + i) s
    event := fun i s => env.event (tick + i) s
    keeps := fun i s p h => env.keeps (tick + i) s p (shared p h)
    permitted := fun i s =>
      let covered := env.permitted (tick + i) s
      ⟨fun p h => covered.1 p (exclusive p h), fun p h => covered.2.1 p (shared p h),
         fun p h => covered.2.2.1 p (shared p h), fun p h => covered.2.2.2 p (shared p h)⟩ }
  obtain ⟨out, trace, call, path, bound, result, returned, stack, grants⟩ :=
    ctr_child entered child atCall childEnv
  have encoding := (input.output result).2
  have saved := result.saved
  rw [atCall] at saved
  refine ⟨out, trace, call, ⟨childEnv, fun _ _ => rfl, fun _ _ => rfl, path⟩, bound,
    result.live, returned, stack, encoding, mask_platform_effects path, ?_, ?_, grants⟩
  · intro r present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl
    · exact saved 0
    · exact saved 1
    · exact saved 2
    · exact saved 3
    · exact saved 4
    · exact saved 5
  · exact mask_preserves_borrow path grants (fun i s p h => env.keeps (tick + i) s p h)

end Discv5.SendWhoareyou.X86_64
