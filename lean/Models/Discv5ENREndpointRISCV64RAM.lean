import Models.RISCV64RAMFrame

noncomputable section

namespace Discv5.ENREndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def writeRAM (s : RAMMachine) (p : Address) (width : Nat) (bytes : BitVec (8 * width)) : RAMMachine :=
  let bytesWritten := (List.range width).foldl
    (fun mem i => mem.insert (p + BitVec.ofNat 64 i).toNat ((bytes >>> (8 * i)).setWidth 8)) s.mem
  {s with mem := bytesWritten}

/-- The platform attests a successful ordinary RAM store edge with a stable
translation. The Sail store instruction still computes the effective virtual
address, reads the source register, and slices its payload. -/
structure OrdinaryWrite (s : RAMMachine) (address physical : Address) (width : Nat) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) width (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ bytes : BitVec (8 * width),
    (mem_write_value (.Physaddr physical) width bytes (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (writeRAM s physical width bytes)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

end Discv5.ENREndpoint.RISCV64
