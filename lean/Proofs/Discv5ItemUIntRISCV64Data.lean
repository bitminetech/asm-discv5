import Proofs.RISCV64LinuxRAMData
import Init.Data.BitVec.Bitblast

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem read_word_aligned (address : Address) (aligned : address.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr address) 8 = true := by
  unfold is_aligned_vaddr Sail.BitVec.toNatInt
  have h := congrArg Int.ofNat aligned
  simpa only [Int.ofNat_tmod, beq_iff_eq] using h

set_option maxRecDepth 20000 in
theorem read_word_single_page (s : RAMMachine) (address : Address)
    (aligned : address.toNat % 8 = 0) :
    (split_on_page_boundary address 8).run s = .ok (8, 0) s := by
  have low : address &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^3 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have same : (address &&& 0xfffffffffffff000#64) =
      ((address + 7#64) &&& 0xfffffffffffff000#64) := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 = (address &&& 0xfffffffffffff000#64) ||| 0#64
    rw [BitVec.or_zero]
  have finish : Sail.BitVec.subInt (Sail.BitVec.addInt address 8) 1 = address + 7#64 := by
    change address + 8#64 - 1#64 = address + 7#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have mask : Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12)) =
      0xfffffffffffff000#64 := rfl
  change (if (address &&& Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))) ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address 8) 1 &&&
        Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12)))
      then (pure (8, 0) : SailM (Int × Int)) else _).run s = _
  simp only [mask, finish, same, beq_self_eq_true, if_true]
  rfl

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
/-- A 64-bit ordinary U-mode load goes through the exact Sail translation, PMA/PMP/RAM
mapping granted by the OS. It never takes the split-page, misaligned or atomic-reservation path. -/
theorem word_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (aligned : address.toNat % 8 = 0)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) :
    (vmem_read_addr (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 8)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_word_single_page s address aligned
  have align := read_word_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

end Discv5.ItemUInt.RISCV64
