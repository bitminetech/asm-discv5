import Proofs.Discv5CopyRISCV64
import Proofs.Discv5StoreBERISCV64RAM
import Proofs.RISCV64LinuxRAMData

namespace Discv5.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM registerByteWrite)

theorem run_store_byte {s : RAMMachine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE 0 (.Regidx 5) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 data source]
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

private theorem execute_load_byte (m : Machine) (byte : BitVec 8)
    (read : (vmem_read (.Regidx 11) 0#64 1 (.Load .Data) false false false).run m =
      .ok (.Ok byte) m) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 5) true 1).run m =
      .ok (.Retire_Success ()) { m with regs := m.regs.insert .x5 (byte.zeroExtend 64) } := by
  simp only [execute_LOAD]
  have read' : (vmem_read (.Regidx 11) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run m = .ok (.Ok byte) m := read
  have assertion : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [run_bind, assertion, read']
  rfl

theorem run_load_byte {mapping : LinuxMapping} {s : Machine} {address status : Address}
    (mode : SATPMode) (known : s.regs.get? .x11 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (satp : (LeanRV64D.Functions.translationMode .User).run s = .ok mode s)
    (loan : OrdinaryRead mapping s address 1 (.Load .Data)) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 5) true 1).run s =
      .ok (.Retire_Success ()) (put s .x5 ((mapping.byteAt address).zeroExtend 64)) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address known]
  have source : (get_transformed_data_addr (.Regidx 11#5) 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      BitVec.add_zero, unmasked]
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user satp loan
  have vm : (vmem_read (.Regidx 11#5) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
    simp only [EStateM.run] at source mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source, mappedRead]
  exact execute_load_byte s (mapping.byteAt address) vm

theorem run_branch (s : Machine) (pc n : Address)
    (atPC : s.regs.get? .PC = some pc) (count : s.regs.get? .x12 = some n)
    (aligned : Sail.BitVec.access (pc + 18#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 18 (.Regidx 0) (.Regidx 12) .BEQ).run s =
      .ok (.Retire_Success ()) (if n = 0#64 then put s .nextPC (pc + 18#64) else s) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 n count]
  have zero : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have target : (sign_extend (m := 64) (18 : BitVec 13)) = 18#64 := rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : n = 0#64
  <;> simp only [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero,
      target, RETIRE_SUCCESS, beq_iff_eq, take, if_true, if_false, branch]

end Discv5.Copy.RISCV64
