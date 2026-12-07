import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5IPLANRISCV64RAM
import Models.Discv5ENREndpointRISCV64RAM
import Init.Data.BitVec.Bitblast

namespace Discv5.ENREndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem read_dword_aligned (address : Address) (aligned : address.toNat % 4 = 0) :
    is_aligned_vaddr (.Virtaddr address) 4 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 4 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 4 = Int.ofNat (address.toNat % 4) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 4)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_dword_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 4 = 0) :
    (split_on_page_boundary address 4).run s = .ok (4, 0) s := by
  have low : address &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^2 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1 = address + 3#64 := by
    change address + 4#64 - 1#64 = address + 3#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 3#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 3#64) &&& 0xfffffffffffff000#64) = true := by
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
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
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
theorem dword_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data))
    (aligned : address.toNat % 4 = 0) :
    (vmem_read_addr (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 4)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_dword_single_page s address aligned
  have align := read_dword_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem virtualWrite4 {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWrite s address physical 4) (aligned : address.toNat % 4 = 0)
    (bytes : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical 4 bytes) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_dword_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := read_dword_single_page s address aligned
  have data := ram.data bytes
  have low : Sail.BitVec.extractLsb bytes 31 0 = bytes := by
    change bytes.extractLsb' 0 32 = bytes
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem virtualWrite8 {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWrite s address physical 8) (aligned : address.toNat % 8 = 0)
    (bytes : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical 8 bytes) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := Discv5.IPLAN.RISCV64.read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := Discv5.IPLAN.RISCV64.read_word_single_page s address aligned
  have data := ram.data bytes
  have low : Sail.BitVec.extractLsb bytes 63 0 = bytes := by
    change bytes.extractLsb' 0 64 = bytes
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

end Discv5.ENREndpoint.RISCV64
