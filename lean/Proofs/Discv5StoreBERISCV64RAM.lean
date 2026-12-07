import Models.Discv5StoreBERISCV64RAM
import Proofs.RISCV64LinuxRAM

namespace Discv5.StoreBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem virtualByteWrite {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryByteWrite s address physical) (byte : BitVec 8) :
    (vmem_write_addr (.Virtaddr address) 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align : is_aligned_vaddr (.Virtaddr address) 1 = true := by
    simp [is_aligned_vaddr]
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data byte
  have low : Sail.BitVec.extractLsb byte 7 0 = byte := by
    change byte.extractLsb' 0 8 = byte
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem registerByteWrite {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (byte : BitVec 8) :
    (vmem_write (.Regidx 10) 0#64 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte) := by
  have read : (rX_bits (.Regidx 10#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address pointer]
  have unmasked := ram.unmasked
  have writes := virtualByteWrite ram byte
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, BitVec.add_zero]

theorem run_store_byte {s : RAMMachine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x6 = some data) :
    (execute_STORE 0 (.Regidx 6) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 data source]
  have writes := registerByteWrite ram pointer (data.truncate 8)
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [low, writes]
  rfl

theorem patchRAM_commute (s : RAMMachine) (p a : Address) (b v : BitVec 8) (apart : p ≠ a) :
    patchRAM (patchRAM s p b) a v = patchRAM (patchRAM s a v) p b := by
  unfold patchRAM
  congr 1
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have keyApart : p.toNat ≠ a.toNat := fun eq => apart (BitVec.eq_of_toNat_eq eq)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · simp [left, Ne.symm keyApart]
  · by_cases right : q = a.toNat
    · simp [right, keyApart]
    · simp [Ne.symm left, Ne.symm right]

end Discv5.StoreBE.RISCV64
