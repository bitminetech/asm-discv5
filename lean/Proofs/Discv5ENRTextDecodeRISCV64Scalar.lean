import Proofs.Discv5ENRTextDecodeRISCV64Retire
import Proofs.Discv5ItemUIntRISCV64Data

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option linter.unusedSimpArgs false

theorem move {s t : Machine} (src dst : regidx) (value : Address)
    (reads : (rX_bits src).run s = .ok value s) (writes : (wX_bits dst value).run s = .ok () t) :
    (execute_RTYPE src (.Regidx 0) dst .ADD).run s = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run s = .ok 0 s := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,reads]
  erw [show (0:Address)+value = value from BitVec.zero_add value,writes]
  rfl

theorem branch_lower {s : Machine} (imm : BitVec 13) (left right : regidx) (a b pc : Address)
    (readLeft : (rX_bits left).run s = .ok a s) (readRight : (rX_bits right).run s = .ok b s)
    (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm right left .BLTU).run s =
      .ok (.Retire_Success ()) (if a.toNat < b.toNat then put s .nextPC (pc + imm.signExtend 64) else s) := by
  have target := permit_jump s (pc + imm.signExtend 64) aligned compressed
  by_cases h : a.toNat < b.toNat <;>
    simp [execute_BTYPE,run_bind,run_pure,readLeft,readRight,run_read s .PC pc atPC,
      RETIRE_SUCCESS,zopz0zI_u,Sail.BitVec.toNatInt,BitVec.ult,h,target,
      show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]

theorem word_read {s : Machine} {mapping : LinuxMapping} {address : Address} (reg : regidx)
    (off origin : Address) (reads : (rX_bits reg).run s = .ok origin s) (atAddr : origin+off = address)
    (transformed : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (status : Address) (mode : SATPMode)
    (statusReg : s.regs.get? .mstatus = some status) (mprv : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (aligned : address.toNat % 8 = 0)
    (grant : OrdinaryRead mapping s address 8 (.Load .Data)) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,reads,atAddr,transformed]
  have value := Discv5.ItemUInt.RISCV64.word_vmem_from_RAM status mode statusReg mprv user translation aligned grant
  simp only [EStateM.run] at addr value
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,addr,value]

theorem execute_word_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (grant : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value, written]
  rfl

theorem byte_read {s : Machine} {mapping : LinuxMapping} {address : Address} (reg : regidx)
    (off origin : Address) (reads : (rX_bits reg).run s = .ok origin s) (atAddr : origin+off = address)
    (transformed : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (status : Address) (mode : SATPMode)
    (statusReg : s.regs.get? .mstatus = some status) (mprv : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (grant : OrdinaryRead mapping s address 1 (.Load .Data)) :
    (vmem_read reg off 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,reads,atAddr,transformed]
  have value := byte_vmem_from_RAM status mode statusReg mprv user translation grant
  simp only [EStateM.run] at addr value
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,addr,value]

theorem execute_byte_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 8)
    (grant : (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst (value.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl,written]
  rfl

end Discv5.ENRTextDecode.RISCV64
