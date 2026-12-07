import Proofs.RISCV64LinuxRAM

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline

theorem read_byte_aligned (address : Address) : is_aligned_vaddr (.Virtaddr address) 1 = true := by
  simp [is_aligned_vaddr]

theorem read_byte_single_page (s : RAMMachine) (address : Address) :
    (split_on_page_boundary address 1).run s = .ok (1, 0) s := by
  have same : Sail.BitVec.subInt (Sail.BitVec.addInt address 1) 1 = address := by
    change address + 1#64 - 1#64 = address
    exact BitVec.add_sub_cancel address 1#64
  simp [split_on_page_boundary, same]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
/-- A one-byte ordinary U-mode load goes through the exact Sail translation, PMA/PMP/RAM
mapping granted by the OS. It never takes the split-page, misaligned or atomic-reservation path. -/
theorem byte_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 1 (.Load .Data)) :
    (vmem_read_addr (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have value : mappedBytes mapping address 1 = mapping.byteAt address := rfl
  have permission : (translate_and_read_value (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mapping.byteAt address)) s := by
    simp [translate_and_read_value, addr, read, value]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_byte_single_page s address
  have align := read_byte_aligned address
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

end Discv5.RISCV64.LinuxRAM
