import ImportedProofs.Discv5ReseedRISCV64.UserStep
import Proofs.AES128CTR.RISCV64SailSites

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64.Op (loadUnsignedWord xorImmediate setIfZero branchNonnegative)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem userRegisters {layout : TranslatedMemory} {m : RegisterMachine} {s expected : CPU}
    {width : Nat} {ast : instruction} (view : VirtualState layout m s) (same : expected.mem = s.mem)
    (execution : ∃ out, (retireScalar width ast).run m = .ok true out ∧
      RegistersAgree out expected ∧ out.mem = m.mem ∧
      SystemRegistersAgree m out ∧ NativeEffects m out) : VirtualRetires layout m width ast expected := by
  obtain ⟨out, retired, regs, memory, effects, stable⟩ := execution
  refine ⟨out, retired, ⟨regs, ?_⟩, effects, RAMFrame.same memory, stable⟩
  intro p observed
  rw [memory, same]
  exact view.ram p observed

theorem userLWU {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s)
    (data : VirtualData layout (setNextPC m (s.advance 4).pc) s)
    (b d : Reg) (imm : BitVec 12)
    (permitted : (Access.read (s.reg b + imm.signExtend 64) .word).permitted s.mem = true) :
    VirtualRetires layout m 4 (.LOAD (imm, .Regidx b, .Regidx d, true, 4))
      ((loadUnsignedWord d b (imm.signExtend 64)).step s) := by
  let next := setNextPC m (s.advance 4).pc
  let a := s.reg b + imm.signExtend 64
  obtain ⟨addr, loan⟩ := data.load b imm .word permitted
  have aligned : a.toNat % 4 = 0 := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at permitted
    exact permitted.1
  obtain ⟨status, atStatus, mprv⟩ := data.profile.status
  obtain ⟨mode, modeRun⟩ := data.profile.translated
  have nativeRead : (vmem_read_addr (.Virtaddr a) 4 (.Load .Data) false false false).run next =
      .ok (.Ok (mappedBytes (readView s.mem layout.observed layout.observed) a 4)) next :=
    Discv5.ENREndpoint.RISCV64.dword_vmem_from_RAM status mode atStatus mprv data.profile.user modeRun loan.ordinary aligned
  rw [readView_bytes, readValue_four] at nativeRead
  change (get_transformed_data_addr (.Regidx b) (imm.signExtend 64) (.Load .Data) 4).run next =
    .ok (.Ext_DataAddr_OK (.Virtaddr a)) next at addr
  have read : (vmem_read (.Regidx b) (imm.signExtend 64) 4 (.Load .Data) false false false).run next =
      .ok (.Ok (s.mem.read32 a)) next := by
    simp only [EStateM.run, a] at addr nativeRead
    simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, addr, nativeRead, a]
  have written := run_writeGpr next d (extend_value true (s.mem.read32 a))
  have value : extend_value true (s.mem.read32 a) = (s.mem.read32 a).zeroExtend 64 := rfl
  simp only [EStateM.run] at read written
  have executed : (executeSupported (.LOAD (imm, .Regidx b, .Regidx d, true, 4))).run next =
      .ok (.Retire_Success ()) (writeGpr next d ((s.mem.read32 a).zeroExtend 64)) := by
    change (execute_LOAD imm (.Regidx b) (.Regidx d) true 4).run next = _
    rw [← value]
    simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.assert, show 4 ≤ Functions.xlen_bytes by decide, sign_extend, Sail.BitVec.signExtend,
      read, written, RETIRE_SUCCESS]
  exact userRegisters view rfl (retireGprEffects m s view.regs 4 _ d _ executed)

theorem userSEQZ {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d b : Reg) :
    VirtualRetires layout m 4 (.ITYPE (1#12, .Regidx b, .Regidx d, .SLTIU)) ((setIfZero d b).step s) := by
  have comparison : (s.reg b).toNat < (BitVec.signExtend 64 (1#12)).toNat ↔ s.reg b = 0 := by
    change (s.reg b).toNat < 1 ↔ s.reg b = 0
    rw [← BitVec.toNat_inj]
    change (s.reg b).toNat < 1 ↔ (s.reg b).toNat = 0
    omega
  let next := setNextPC m (s.advance 4).pc
  have executes := run_ITYPE next s (view.regs.next _) d b 1#12 .SLTIU
  simp only [comparison] at executes
  exact userRegisters view rfl (retireGprEffects m s view.regs 4 (.ITYPE (1#12, .Regidx b, .Regidx d, .SLTIU)) d _ executes)

theorem userXORI {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d b : Reg) (imm : BitVec 12) :
    VirtualRetires layout m 4 (.ITYPE (imm, .Regidx b, .Regidx d, .XORI))
      ((xorImmediate d b (imm.signExtend 64)).step s) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4 (.ITYPE (imm, .Regidx b, .Regidx d, .XORI)) d _
    (run_ITYPE _ s (view.regs.next _) d b imm .XORI))

theorem userBGEZ {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s)
    (profile : UserDecodeProfile (setNextPC m (s.advance 4).pc))
    (x : Reg) (imm : BitVec 13) (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    VirtualRetires layout m 4 (.BTYPE (imm, .Regidx 0, .Regidx x, .BGE))
      ((branchNonnegative x (imm.signExtend 64)).step s) := by
  let pc := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m pc
  let ast : instruction := .BTYPE (imm, .Regidx 0, .Regidx x, .BGE)
  have registers := view.regs.next pc
  have stable := SystemRegistersAgree.setNextPC m pc
  have effect := run_BTYPE next s registers x 0 imm .BGE _ aligned profile.misa (by decide)
  have compare : branchTaken .BGE (s.reg x) (s.reg 0) = decide (0 ≤ (s.reg x).toInt) := by
    simp only [branchTaken, reg_zero]
    rfl
  by_cases taken : 0 ≤ (s.reg x).toInt
  · have executes : (executeSupported ast).run next = .ok (.Retire_Success ()) (setNextPC next target) := by
      simpa only [compare, decide_eq_true taken, if_true] using effect
    have retired := run_retireScalar m (setNextPC next target) s view.regs 4 ast target
      executes (lookup_setNextPC next target)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_pos taken]
    refine userRegisters view rfl ⟨_, retired, (registers.next target).setPC target, rfl, ?_, ?_⟩
    · exact (stable.trans (SystemRegistersAgree.setNextPC next target)).trans
        (SystemRegistersAgree.setPC _ _)
    · exact ((NativeEffects.next m pc).trans (NativeEffects.next next target)).trans
        (NativeEffects.pc (setNextPC next target) target)
  · have executes : (executeSupported ast).run next = .ok (.Retire_Success ()) next := by
      simpa only [compare, decide_eq_false taken, Bool.false_eq_true, if_false] using effect
    have retired := run_retireScalar m next s view.regs 4 ast pc executes (lookup_setNextPC m pc)
    simp only [Crypto.AES128CTR.RISCV64.Op.step, if_neg taken]
    refine userRegisters view rfl ⟨_, retired, registers.setPC pc, rfl, ?_, ?_⟩
    · exact stable.trans (SystemRegistersAgree.setPC next pc)
    · exact (NativeEffects.next m pc).trans (NativeEffects.pc next pc)

end Discv5.SendWhoareyou.RISCV64
