import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

structure VirtualState (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : layout.Agrees m s.mem

structure VirtualData (layout : TranslatedMemory) (m : RegisterMachine) (s : CPU) : Prop where
  profile : LinuxDataProfile m
  load : ∀ x (delta : BitVec 12) (w : Width), (Access.read (s.reg x + delta.signExtend 64) w).permitted s.mem = true →
    (get_transformed_data_addr (.Regidx x) (delta.signExtend 64) (.Load .Data) w.bytes).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg x + delta.signExtend 64))) m ∧
    VirtualRead layout m s.mem (s.reg x + delta.signExtend 64) w.bytes (.Load .Data)
  store : ∀ x (delta : BitVec 12) (w : Width), (Access.write (s.reg x + delta.signExtend 64) w).permitted s.mem = true →
    (get_transformed_data_addr (.Regidx x) (delta.signExtend 64) (.Store .Data) w.bytes).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg x + delta.signExtend 64))) m ∧
    OrdinaryScalarWrite m (s.reg x + delta.signExtend 64) (layout.backing (s.reg x + delta.signExtend 64)) w ∧
    layout.StoreSpan (s.reg x + delta.signExtend 64) (layout.backing (s.reg x + delta.signExtend 64)) w.bytes

def VirtualRetires (layout : TranslatedMemory) (m : RegisterMachine)
    (bytes : Nat) (ast : instruction) (expected : CPU) : Prop :=
  ∃ out, (retireScalar bytes ast).run m = .ok true out ∧
    VirtualState layout out expected ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out

private theorem virtualRegisters {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {i : instruction} {op : Op} {bytes : Nat}
    (view : VirtualState layout m s) (same : ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem)
    (exec : ∃ out, (retireScalar bytes i).run m = .ok true out ∧
      RegistersAgree out ((⟨op,bytes⟩ : Instruction).step s) ∧ out.mem = m.mem ∧
      SystemRegistersAgree m out ∧ NativeEffects m out) : VirtualRetires layout m bytes i ((⟨op,bytes⟩ : Instruction).step s) := by
  obtain ⟨out, ran, regs, mem, sys, effects⟩ := exec
  refine ⟨out, ran, ⟨regs, ?_⟩, sys, RAMFrame.same mem,effects⟩
  intro q visit
  rw [mem, same]
  exact view.ram q visit

theorem loadVirtualRetires {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {bytes : Nat}
    (data : VirtualData layout (setNextPC m (s.advance bytes).pc) s)
    (b d : Reg) (delta : BitVec 12) (w : Width)
    (perm : (Access.read (s.reg b + delta.signExtend 64) w).permitted s.mem = true) :
    let ast : instruction := .LOAD (delta, .Regidx b, .Regidx d, w == .byte, w.bytes)
    VirtualRetires layout m bytes ast ((⟨.load w d b (delta.signExtend 64), bytes⟩ : Instruction).step s) ∧
      NoRedirect (setNextPC m (s.advance bytes).pc) ast := by
  dsimp only
  obtain ⟨addr, loan⟩ := data.load b delta w perm
  have aligned : (s.reg b + delta.signExtend 64).toNat % w.bytes = 0 :=
    by
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at perm
      exact perm.1
  let next := setNextPC m (s.advance bytes).pc
  have executed : (executeSupported (.LOAD (delta, .Regidx b, .Regidx d, w == .byte, w.bytes))).run next =
      .ok (.Retire_Success ()) (writeGpr next d (w.load s.mem (s.reg b + delta.signExtend 64))) :=
    readVirtual data.profile b d delta w _ _ addr loan.ordinary aligned
  exact ⟨virtualRegisters view rfl (retireGprEffects m s view.regs bytes _ d _ executed),
    noRedirect_of_success executed⟩

theorem storeVirtualRetires {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {bytes : Nat}
    (data : VirtualData layout (setNextPC m (s.advance bytes).pc) s)
    (b r : Reg) (delta : BitVec 12) (w : Width)
    (perm : (Access.write (s.reg b + delta.signExtend 64) w).permitted s.mem = true) :
    let ast : instruction := .STORE (delta, .Regidx r, .Regidx b, w.bytes)
    VirtualRetires layout m bytes ast ((⟨.store w r b (delta.signExtend 64), bytes⟩ : Instruction).step s) ∧
      NoRedirect (setNextPC m (s.advance bytes).pc) ast := by
  dsimp only
  obtain ⟨addr, loan, span⟩ := data.store b delta w perm
  have aligned : (s.reg b + delta.signExtend 64).toNat % w.bytes = 0 :=
    by
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at perm
      exact perm.1
  let nextPC := (s.advance bytes).pc
  let next := setNextPC m nextPC
  let a := s.reg b + delta.signExtend 64
  let written := NativeWrite next (layout.backing a) (s.reg r) w
  have executed : (executeSupported (.STORE (delta, .Regidx r, .Regidx b, w.bytes))).run next =
      .ok (.Retire_Success ()) written :=
    storeVirtual (view.regs.next _) b r delta w _ addr loan aligned
  have writtenRegs : written.regs = next.regs := NativeWrite.regs _ _ _ _
  have stable : SystemRegistersAgree next written := fun register _ => by rw [writtenRegs]
  have retired := run_retireScalar m written s view.regs bytes _ nextPC executed
    (by rw [writtenRegs]; exact lookup_setNextPC m nextPC)
  have regs := ((view.regs.next nextPC).of_regs_eq writtenRegs).setPC nextPC
  have ram := NativeWrite.agrees layout next s.mem (show layout.Agrees next s.mem from view.ram)
    a (layout.backing a) w (s.reg r) span
  refine ⟨⟨setPC written nextPC, retired, ⟨⟨regs.pc, regs.gprs⟩, ram⟩, ?_, ?_, ?_⟩,
    noRedirect_of_success executed⟩
  · exact ((SystemRegistersAgree.setNextPC m _).trans stable).trans (SystemRegistersAgree.setPC written _)
  · exact NativeWrite.frame layout next a (layout.backing a) w (s.reg r) span
  · have unchanged : NativeEffects next written := by
      cases w <;> exact ⟨rfl,rfl,rfl,rfl⟩
    exact ((NativeEffects.next m nextPC).trans unchanged).trans (NativeEffects.pc written nextPC)

private theorem projectedArithmetic {op : Op} (valid : validOperands op = true) :
    arithmeticImmediate op := by
  cases op <;> simp_all [arithmeticImmediate, validOperands]

private theorem projectedControl {s : CPU} {op : Op} (even : s.pc.toNat % 2 = 0)
    (valid : validOperands op = true) : controlImmediate s op := by
  cases op <;> simp_all [controlImmediate, validOperands, evenAddress_add even]

theorem retireVirtualControl {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {bytes : Nat} (op : Op) (ast : instruction)
    (form : controlInstruction op = some ast) (fits : controlImmediate s op)
    (profile : UserDecodeProfile (setNextPC m (s.advance bytes).pc)) :
    VirtualRetires layout m bytes ast ((⟨op,bytes⟩ : Instruction).step s) ∧
      NoRedirect (setNextPC m (s.advance bytes).pc) ast := by
  let nextPC := (s.advance bytes).pc
  let next := setNextPC m nextPC
  have misa : m.regs.get? .misa = some 0x800000000014112d := by
    simpa [setNextPC, Std.ExtDHashMap.get?_insert] using profile.misa
  cases op
  all_goals
    try
      change (none : Option instruction) = some ast at form
      cases form
  case branch test l r imm =>
    obtain rfl := Option.some.inj form
    obtain ⟨encoding, aligned⟩ := fits
    have aligned' : Sail.BitVec.access (s.pc + (imm.setWidth 13).signExtend 64) 0 = 0#1 :=
      by rw [encoding]; exact aligned
    have abstract : ((⟨Op.branch test l r imm, bytes⟩ : Instruction).step s).mem = s.mem := by
      simp only [Instruction.step]
      split <;> rfl
    constructor
    · apply virtualRegisters view abstract
      simpa only [encoding] using retireBranchEffects m s view.regs bytes test l r
        (imm.setWidth 13) _ aligned' misa (by decide)
    · have terminal (b : bop) :
          NoRedirect next (.BTYPE (imm.setWidth 13, .Regidx r, .Regidx l, b)) :=
        noRedirect_of_success (run_BTYPE next s (view.regs.next nextPC) l r (imm.setWidth 13) b _
          aligned' profile.misa (by decide))
      cases test
      · exact terminal .BEQ
      · exact terminal .BNE
      · exact terminal .BLTU
      · exact terminal .BGEU
  case jump imm =>
    obtain rfl := Option.some.inj form
    obtain ⟨encoding, aligned⟩ := fits
    have aligned' : Sail.BitVec.access (s.pc + (imm.setWidth 21).signExtend 64) 0 = 0#1 :=
      by rw [encoding]; exact aligned
    constructor
    · apply virtualRegisters view rfl
      simpa only [encoding] using retireJumpEffects m s view.regs bytes (imm.setWidth 21)
        _ aligned' misa (by decide)
    · exact noRedirect_of_success
        (run_JAL next s (view.regs.next nextPC) 0 (imm.setWidth 21) nextPC _
          (lookup_setNextPC m nextPC) aligned' profile.misa (by decide))
  case ret =>
    obtain rfl := Option.some.inj form
    obtain ⟨out, ran, regs, mem, sys, effects, terminal⟩ :=
      retireUserReturn m s view.regs bytes _ misa (by decide) profile.landing
    exact ⟨virtualRegisters view rfl ⟨out, ran, regs, mem, sys, effects⟩, terminal⟩

theorem representedVirtual {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {bytes : Nat} (i : instruction) (op : Op)
    (form : represents i op) (valid : validOperands op = true) (even : s.pc.toNat % 2 = 0)
    (profile : UserDecodeProfile (setNextPC m (s.advance bytes).pc))
    (data : VirtualData layout (setNextPC m (s.advance bytes).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    VirtualRetires layout m bytes i ((⟨op,bytes⟩ : Instruction).step s) ∧
      NoRedirect (setNextPC m (s.advance bytes).pc) i := by
  rcases form with arithmetic | control | memory
  · have unchanged : ((⟨op,bytes⟩ : Instruction).step s).mem = s.mem := by
      cases op
      case store => cases arithmetic
      case branch => cases arithmetic
      all_goals rfl
    have imm := projectedArithmetic valid
    let next := setNextPC m (s.advance bytes).pc
    have terminal := sha_arithmetic_noRedirect next s (view.regs.next (s.advance bytes).pc) op i arithmetic imm
    obtain ⟨dst,value,executed,expected⟩ := run_sha_arithmetic next s (view.regs.next (s.advance bytes).pc) op i arithmetic imm
    refine ⟨virtualRegisters view unchanged ?_,terminal⟩
    rw [expected bytes]
    exact retireGprEffects m s view.regs bytes i dst value executed
  · exact retireVirtualControl view op i control (projectedControl even valid) profile
  · cases op <;> try (change (none : Option instruction) = some i at memory; cases memory)
    case load w d b imm =>
      obtain rfl := Option.some.inj memory
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have step := loadVirtualRetires view (bytes := bytes) data b d (imm.setWidth 12) w
      rw [field] at step
      exact step (permissions _ (by simp [Op.accesses]))
    case store w r b imm =>
      obtain rfl := Option.some.inj memory
      have field : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
      have step := storeVirtualRetires view (bytes := bytes) data b r (imm.setWidth 12) w
      rw [field] at step
      exact step (permissions _ (by simp [Op.accesses]))

theorem projectedVirtual {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {i : instruction} {op : Op} {bytes : Nat}
    (projection : scalarOp i = some op) (valid : validOperands op = true) (even : s.pc.toNat % 2 = 0)
    (profile : UserDecodeProfile (setNextPC m (s.advance bytes).pc))
    (data : VirtualData layout (setNextPC m (s.advance bytes).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    VirtualRetires layout m bytes i ((⟨op,bytes⟩ : Instruction).step s) := by
  unfold scalarOp at projection
  split at projection
  case h_1 raw =>
    obtain rfl := Option.some.inj projection
    apply virtualRegisters view rfl
    have eq : ((⟨.addi 0 0 0, bytes⟩ : Instruction).step s) = (s.advance bytes).put 0 0 := by
      simp [Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
    rw [eq]
    exact retireGprEffects m s view.regs bytes (.C_NOP raw) 0 0 rfl
  case h_2 =>
    split at projection
    case h_1 base redirect =>
      obtain ⟨retires, terminal⟩ := representedVirtual view base op
        (scalar_represents base op projection) valid even profile data permissions
      unfold VirtualRetires at retires ⊢
      rw [retireScalar_of_expansion m s view.regs bytes i base _ terminal]
      · exact retires
      · rw [executes_expanded redirect]
        rfl
    case h_2 =>
      exact (representedVirtual view i op (scalar_represents i op projection) valid even profile data permissions).1


end Discv5.Reseed.RISCV64
