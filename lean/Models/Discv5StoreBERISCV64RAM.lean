import Models.Discv5StoreBERISCV64
import Models.RISCV64LinuxRAM

noncomputable section

namespace Discv5.StoreBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def patchRAM (s : RAMMachine) (physical : Address) (byte : BitVec 8) : RAMMachine :=
  { s with mem := s.mem.insert physical.toNat byte }

/-- The platform's ordinary RAM store edge. Virtual addresses undergo actual
Sail translation to the chosen physical address, with a stable, pre-established
mapping, ordinary PMA, and without page-table bookkeeping. The permissions and
physical RAM grants belong to the environment. The checked Sail instruction
handler above this edge still computes its own address and operand bytes. -/
structure OrdinaryByteWrite (s : RAMMachine) (address physical : Address) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 1 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ byte : BitVec 8,
    (mem_write_value (.Physaddr physical) 1 byte (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  page : (split_on_page_boundary address 1).run s = .ok (1, 0) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

end Discv5.StoreBE.RISCV64
