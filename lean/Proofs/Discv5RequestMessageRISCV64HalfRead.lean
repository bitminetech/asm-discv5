import Proofs.RISCV64LinuxRAMData
import Init.Data.BitVec.Bitblast

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem read_half_aligned (address : Address) (aligned : address.toNat % 2 = 0) :
    is_aligned_vaddr (.Virtaddr address) 2 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 2 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 2 = Int.ofNat (address.toNat % 2) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 2)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_half_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 2 = 0) :
    (split_on_page_boundary address 2).run s = .ok (2, 0) s := by
  have low : address &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^1 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(2 : Nat) : Int)) 1 = address + 1#64 := by
    change address + 2#64 - 1#64 = address + 1#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 1#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 1#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(2 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem half_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 2 (.Load .Data))
    (aligned : address.toNat % 2 = 0) :
    (vmem_read_addr (.Virtaddr address) 2 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 2)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 2 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 2)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_half_single_page s address aligned
  have align := read_half_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

end Discv5.RequestMessage.RISCV64
