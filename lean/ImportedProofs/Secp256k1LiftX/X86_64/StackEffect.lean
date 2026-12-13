import ImportedProofs.Secp256k1LiftX.X86_64.Linked
import Proofs.X25519Invert.X86RoundFrame
import Proofs.X86_64.ScalarControl

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.X86_64 (ScalarLeaf ScalarForm keepsStack keep_stack)

def stackLimit : Nat := 440

private def binaryEffect (kind : BinKind) (size : Size) (dst src : Operand) : Option Int :=
  match size, dst, src with
  | .q, .reg .rsp false, .imm n =>
    match kind with
    | .sub => some (Int.ofNat n.toNat)
    | .add => some (-Int.ofNat n.toNat)
    | _ => none
  | _, _, _ => none

private def extraEffect : Op → Option Int
  | .push sz op =>
    match sz, op with
    | .q, .reg _ false => some 8
    | _, _ => none
  | .call target =>
    match target with
    | .rel _ => some 8
    | _ => none
  | .pop sz op =>
    match sz, op with
    | .q, .reg r false => if r = .rsp then none else some (-8)
    | _, _ => none
  | .ret => some (-8)
  | .bin kind size dst src => binaryEffect kind size dst src
  | .muldiv .mul .q _ => some 0
  | .imulr .q dst _ _ | .cmov _ .q dst _ => if dst = .rsp then none else some 0
  | _ => none

/-- Displacement counted downwards from the end of the incoming return slot. -/
def stackEffect (i : Instr) : Option Int :=
  if keepsStack i then some 0 else extraEffect i.op

def stackStep (n : Nat) (i : Instr) : Option Nat := do
  let delta ← stackEffect i
  let next := (n : Int) + delta
  if 8 ≤ n ∧ 0 ≤ next ∧ next ≤ (stackLimit : Int) then some next.toNat else none

def stackRun : Nat → List Instr → Option Nat
  | n, [] => some n
  | n, i :: rest => (stackStep n i).bind fun next => stackRun next rest

theorem stack_run_append (n : Nat) (front back : List Instr) :
    stackRun n (front ++ back) = (stackRun n front).bind fun q => stackRun q back := by
  induction front generalizing n with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, stackRun]
    cases stackStep n i with
    | none => rfl
    | some q => exact ih q

theorem stack_append {n mid stop : Nat} {front back : List Instr}
    (p : stackRun n front = some mid) (q : stackRun mid back = some stop) :
    stackRun n (front ++ back) = some stop := by
  rw [stack_run_append, p]
  exact q

theorem stack_step_limit {n next : Nat} {i : Instr} (h : stackStep n i = some next) :
    next ≤ stackLimit ∧ ∃ delta, stackEffect i = some delta ∧ (next : Int) = n + delta := by
  unfold stackStep at h
  obtain ⟨delta, effect, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next fit =>
    have eq := Option.some.inj h
    subst next
    exact ⟨by omega, delta, effect, by omega⟩
  next => contradiction


theorem stack_step_active {n next : Nat} {i : Instr} (h : stackStep n i = some next) : 8 ≤ n := by
  unfold stackStep at h
  obtain ⟨delta, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next live => exact live.1
  next => contradiction

private def sp (s : Cpu) : Val := s.regs.get .rsp

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 6000 in
private theorem scalar_stack {i : Instr} {delta : Int} (h : ScalarLeaf i)
    (effect : stackEffect i = some delta) (s : Cpu) (live : s.ms = none)
    (after : (step i s).ms = none) :
    sp (step i s) = sp s - BitVec.ofInt 64 delta := by
  obtain ⟨op, len⟩ := i
  obtain ⟨shape, eq⟩ := h
  change op = shape.op at eq
  subst op
  by_cases keep : keepsStack ⟨shape.op, len⟩ = true
  · have zero : delta = 0 := (Option.some.inj (by simpa [stackEffect, keep] using effect)).symm
    rw [zero]
    change sp (step ⟨shape.op, len⟩ s) = sp s - 0#64
    rw [BitVec.sub_zero]
    exact keep_stack shape len s live keep
  · unfold stackEffect at effect
    rw [if_neg keep] at effect
    cases shape with
    | push r =>
      change some (8 : Int) = some delta at effect
      obtain rfl := Option.some.inj effect
      simp [sp, ScalarForm.op, step, Cpu.stopped, live, Cpu.push, Cpu.writeMem,
        Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]
    | pop r =>
      change (if r = .rsp then none else some (-8 : Int)) = some delta at effect
      by_cases notStack : r = .rsp
      · simp [notStack] at effect
      · have eq : (-8 : Int) = delta := by simpa [notStack] using effect
        subst delta
        simp [sp, ScalarForm.op, step, Cpu.stopped, live, Cpu.popValue, Cpu.writeOperand,
          Cpu.setReg, Cpu.readMem, Cpu.setRip, Size.bytes, Value.writeView,
          Regs.get_set_ne, notStack, BitVec.sub_eq_add_neg]
    | ret =>
      change some (-8 : Int) = some delta at effect
      obtain rfl := Option.some.inj effect
      by_cases target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      · simp [sp, ScalarForm.op, step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg,
          Value.writeView, target,
          BitVec.sub_eq_add_neg]
      · simp [sp, ScalarForm.op, step, Cpu.stopped, live, Cpu.readMem, Cpu.halt,
          target] at after
    | bin k sz dst src =>
      change extraEffect (.bin k sz dst src) = some delta at effect
      change binaryEffect k sz dst src = some delta at effect
      unfold binaryEffect at effect
      split at effect <;> try contradiction
      split at effect <;> try contradiction
      all_goals obtain rfl := Option.some.inj effect
      all_goals
        simp [sp, ScalarForm.op, step, Cpu.stopped, live, wellFormed2,
          Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
          Value.writeView, Cpu.setFlags, Flags.addResult, Flags.subResult, BitVec.sub_eq_add_neg, BitVec.ofInt_neg]
    | count inc sz dst =>
      cases inc <;> simp [ScalarForm.op, extraEffect] at effect
    | _ => simp [ScalarForm.op, extraEffect] at effect


private def Effect (i : Instr) (delta : Int) : Prop :=
  ∀ s : Cpu, s.ms = none → (step i s).ms = none →
    sp (step i s) = sp s - BitVec.ofInt 64 delta

private theorem direct_stack (disp : Val) (delta : Int)
    (h : stackEffect ⟨.call (.rel disp), 5⟩ = some delta) :
    Effect ⟨.call (.rel disp), 5⟩ delta := by
  change some (8 : Int) = some delta at h
  obtain rfl := Option.some.inj h
  intro s live after
  by_cases target : canonical (s.rip + 5#64 + disp) = true
  · rw [step_call_rel (s := s) _ live target]
    rfl
  · simp [step, Cpu.stopped, live, target, Cpu.halt] at after

private theorem cmov_stack (cc : Cc) (dst : GPR) (src : Operand) (len : Nat) (delta : Int)
    (h : stackEffect ⟨.cmov cc .q dst src, len⟩ = some delta) :
    Effect ⟨.cmov cc .q dst src, len⟩ delta := by
  change (if dst = .rsp then none else some (0 : Int)) = some delta at h
  by_cases different : dst = .rsp
  · simp [different] at h
  · have zero : delta = 0 := by simpa [different, eq_comm] using h
    subst delta
    intro s live _
    by_cases lock : src.locked = true <;> by_cases guard : cc.eval s.flags = true <;>
      simp [sp, step, Cpu.stopped, live, Op.lockIllegal, lock, guard,
        Cpu.halt, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, different]

private theorem mul_stack (src : Operand) (len : Nat) (delta : Int) (unlocked : src.locked = false)
    (h : stackEffect ⟨.muldiv .mul .q src, len⟩ = some delta) :
    Effect ⟨.muldiv .mul .q src, len⟩ delta := by
  change some (0 : Int) = some delta at h
  obtain rfl := Option.some.inj h
  intro s live _
  change sp (step (Crypto.X86_64.mulOperand src len) s) = sp s - 0#64
  rw [Crypto.X86_64.step_multiply _ _ _ live unlocked]
  simp [sp, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem imul_stack (dst : GPR) (src : Operand) (imm : Option Val) (len : Nat)
    (delta : Int) (unlocked : src.locked = false)
    (h : stackEffect ⟨.imulr .q dst src imm, len⟩ = some delta) :
    Effect ⟨.imulr .q dst src imm, len⟩ delta := by
  change (if dst = .rsp then none else some (0 : Int)) = some delta at h
  by_cases different : dst = .rsp
  · simp [different] at h
  · have zero : delta = 0 := by simpa [different, eq_comm] using h
    subst delta
    intro s live _
    rw [step_imulr _ _ _ _ live (by decide) unlocked]
    cases imm <;> simp [sp, Regs.get_set_ne, different]

private theorem negate_stack (delta : Int)
    (h : stackEffect ⟨.un .neg .q (.reg .rax), 3⟩ = some delta) :
    Effect ⟨.un .neg .q (.reg .rax), 3⟩ delta := by
  change some (0 : Int) = some delta at h
  obtain rfl := Option.some.inj h
  intro s live _
  simp (config := {decide := true}) [sp, step_neg_reg, Live, live]

private theorem field_stack {i : Instr} {delta : Int}
    (form : Crypto.Kzg.FrMul.X86_64.LocalForm i) (h : stackEffect i = some delta) : Effect i delta := by
  cases form with
  | base core =>
    cases core with
    | scalar attached => exact scalar_stack attached h
    | select cc dst source len _ shape => subst i; exact cmov_stack cc dst (.mem source) len delta h
    | selectRegister cc dst source len shape => subst i; exact cmov_stack cc dst (.reg source) len delta h
  | product src len shape => subst i; exact mul_stack (.reg src) len delta rfl h
  | factor dst src len unlocked shape => subst i; exact imul_stack dst (.mem src) none len delta unlocked h

private theorem power_stack {i : Instr} {delta : Int}
    (form : Crypto.X25519.Invert.X86_64.LinkedForm i) (h : stackEffect i = some delta) : Effect i delta := by
  open Crypto.X25519.Invert.X86_64 in
  cases form with
  | localInstruction core =>
    cases core with
    | scalar attached => exact scalar_stack attached h
    | conditional dst src len shape => subst i; exact cmov_stack .ne dst (.reg src) len delta h
    | multiply src len shape => subst i; exact mul_stack (.reg src) len delta rfl h
    | multiplyMemory ea len unlocked shape => subst i; exact mul_stack (.mem ea) len delta unlocked h
    | multiplyLow dst src imm len shape => subst i; exact imul_stack dst (.reg src) imm len delta rfl h
  | directCall disp shape => subst i; exact direct_stack disp delta h
  | variableShift shape =>
    subst i
    change some (0 : Int) = some delta at h
    obtain rfl := Option.some.inj h
    intro s live _
    change sp (step shiftByCL s) = sp s - 0#64
    rw [BitVec.sub_zero]
    exact shiftCL_keeps s live .rsp (by decide)
  | testByte shape =>
    subst i
    exact scalar_stack ⟨ScalarForm.bin .test .b (.reg .rax) (.imm 1), rfl⟩ h
  | roundBranch shape =>
    subst i
    exact scalar_stack ⟨ScalarForm.branch .ge (-72#64), rfl⟩ h

theorem instruction_stack {base : Val} {r : Routine} {i : Instr} {delta : Int}
    (form : (family base).form r i) (h : stackEffect i = some delta)
    (s : Cpu) (live : s.ms = none) (after : (step i s).ms = none) :
    s.regs.get .rsp - BitVec.ofInt 64 delta = (step i s).regs.get .rsp := by
  symm
  change sp (step i s) = sp s - BitVec.ofInt 64 delta
  cases r with
  | lift =>
    change Crypto.P256.PointLoad.X86_64.ImageForm .parent i at form
    cases form with
    | parent localForm =>
      cases localForm with
      | scalar attached => exact scalar_stack attached h s live after
      | negate shape => subst i; exact negate_stack delta h s live after
    | call disp => exact direct_stack disp delta h s live after
  | power => exact power_stack form h s live after
  | multiply => exact field_stack form h s live after
  | add | subtract =>
    change Crypto.P256.PointLoad.X86_64.ImageForm (.field _) i at form
    cases form with
    | field known => exact field_stack known h s live after

end Discv5.Imported.Secp256k1LiftX.X86_64
