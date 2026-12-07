import Proofs.RISCV64LinuxRAMData

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem read_double_aligned (address : Address) (aligned : address.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr address) 8 = true := by
  change ((Int.ofNat address.toNat).tmod 8 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 8 = Int.ofNat (address.toNat % 8) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 8)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

private theorem page_mask (address : Address) :
    address &&& 0xfffffffffffff000#64 = (address >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  change (address &&& (BitVec.allOnes 64 <<< 12)).getLsbD i = _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases low : i < 12
  · simp [low]
  · have adjust : 12 + (i - 12) = i := by omega
    have high : i - 12 < 64 := by omega
    simp [low, adjust, high, inside]

theorem read_double_single_page (s : RAMMachine) (address : Address)
    (aligned : address.toNat % 8 = 0) :
    (split_on_page_boundary address 8).run s = .ok (8, 0) s := by
  have endInBounds : address.toNat + 7 < 2^64 := by
    have := address.isLt
    omega
  have lastNat : (address + 7#64).toNat = address.toNat + 7 := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt endInBounds]
  have page : (address >>> 12) = ((address + 7#64) >>> 12) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, lastNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have endAddress : Sail.BitVec.subInt (Sail.BitVec.addInt address (Int.ofNat 8)) 1 = address + 7#64 := by
    change address + 8#64 - 1#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pageMatch :
      (address &&& Sail.BitVec.updateSubrange (ones (n := 64) : Address)
          (LeanRV64D.Functions.pagesize_bits -i 1) 0 (zeros (n := ((12 -i 1) -i (0 -i 1))))) =
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (Int.ofNat 8)) 1) &&&
        Sail.BitVec.updateSubrange (ones (n := 64) : Address)
          (LeanRV64D.Functions.pagesize_bits -i 1) 0 (zeros (n := ((12 -i 1) -i (0 -i 1)))) := by
    change address &&& 0xfffffffffffff000#64 =
      Sail.BitVec.subInt (Sail.BitVec.addInt address (Int.ofNat 8)) 1 &&& 0xfffffffffffff000#64
    rw [endAddress, page_mask, page_mask, ← page]
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i splitRequired
    exact False.elim (splitRequired (beq_iff_eq.mpr pageMatch))


set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
/-- A eight-byte aligned ordinary U-mode load goes through the exact Sail translation, PMA/PMP/RAM
mapping granted by the OS. It never takes the split-page, misaligned or atomic-reservation path. -/
theorem double_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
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
  have stepPage := read_double_single_page s address aligned
  have align := read_double_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

end Discv5.Model.NodeCount.RISCV64
