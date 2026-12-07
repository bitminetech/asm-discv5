import Proofs.Discv5ENRTextDecodeRISCV64Enter
import Proofs.Discv5NodeRemoveRISCV64Store

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM)
open Discv5.Model.NodeRemove.RISCV64 (write_byte_from_register write_word_from_register run_storeByte run_storeWord)

theorem store_byte_at {p : Placement} {s : Machine} {base addr origin value : Address}
    (i : Fin 144) (src dst : GPR) (imm : BitVec 12) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .STORE (imm,src.index,dst.index,1))
    (pSrc : src.get s = some value) (pDst : dst.get s = some origin)
    (address : origin + imm.signExtend 64 = addr)
    (ram : let stage := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      OrdinaryByteWrite stage addr (p.physical addr)) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let stage := put s .nextPC next
    (retireWithin base).run s =
      .ok true (put (patchRAM stage (p.physical addr) (value.setWidth 8)) .PC next) := by
  intro next stage
  have valueAt : src.get stage = some value := by unfold stage; rw [GPR.get_next]; exact pSrc
  have destAt : dst.get stage = some origin := by unfold stage; rw [GPR.get_next]; exact pDst
  have write := write_byte_from_register ram dst.index origin (imm.signExtend 64)
    (GPR.run_get stage dst origin destAt) address (value.setWidth 8)
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (patchRAM stage (p.physical addr) (value.setWidth 8)) := by
    rw [opcode]
    exact run_storeByte src.index dst.index imm value (GPR.run_get stage src value valueAt) write
  have target : (patchRAM stage (p.physical addr) (value.setWidth 8)).regs.get? .nextPC = some next :=
    read_put _ _ _
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec target

theorem store_word_at {p : Placement} {s : Machine} {base addr origin value : Address}
    (i : Fin 144) (src dst : GPR) (imm : BitVec 12) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .STORE (imm,src.index,dst.index,8))
    (pSrc : src.get s = some value) (pDst : dst.get s = some origin)
    (address : origin + imm.signExtend 64 = addr) (aligned : addr.toNat % 8 = 0)
    (ram : let stage := put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)
      OrdinaryWrite stage addr (p.physical addr) 8) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    let stage := put s .nextPC next
    (retireWithin base).run s = .ok true (put (writeRAM stage (p.physical addr) 8 value) .PC next) := by
  intro next stage
  have valueAt : src.get stage = some value := by unfold stage; rw [GPR.get_next]; exact pSrc
  have destAt : dst.get stage = some origin := by unfold stage; rw [GPR.get_next]; exact pDst
  have write := write_word_from_register ram dst.index origin (imm.signExtend 64)
    (GPR.run_get stage dst origin destAt) address aligned value
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (writeRAM stage (p.physical addr) 8 value) := by
    rw [opcode]
    exact run_storeWord src.index dst.index imm value (GPR.run_get stage src value valueAt) write
  have target : (writeRAM stage (p.physical addr) 8 value).regs.get? .nextPC = some next :=
    read_put _ _ _
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec target

end Discv5.ENRTextDecode.RISCV64
