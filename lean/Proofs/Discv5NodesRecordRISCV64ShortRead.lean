import Proofs.Discv5NodesRecordRISCV64DistanceLoan
import Proofs.Discv5RequestMessageRISCV64HalfRead

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (add_immediate put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_byte_result branchTaken)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem load_half_result {s : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 16)
    (grant : (vmem_read src (imm.signExtend 64) 2 (.Load .Data) false false false).run s =
      .ok (.Ok value) s) :
    (execute_LOAD imm src dst true 2).run s = .ok (.Retire_Success ()) (assignGPR s dst (value.zeroExtend 64)) := by
  have checkWidth : ((LeanRV64D.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl,assignGPR_run]
  rfl


structure ByteRead (p : Placement) (s : Machine) (addr : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  dataProfile : ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  addressUnmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  ram : OrdinaryRead (view p s) s addr 1 (.Load .Data)
  aligned : addr.toNat % 1 = 0

theorem mapped_byte_load {p : Placement} {s : Machine} (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (input : ByteRead p s (origin + imm.signExtend 64)) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 1)) s := by
  let addr := origin + imm.signExtend 64
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := input.dataProfile
  have low := byte_vmem_from_RAM status mode atStatus mprv input.user translation input.ram
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      input.addressUnmasked,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr,mappedBytes]

theorem load_byte {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt i).scalar = .LOAD (imm, src, dst, true, 1))
    (known : decodeGPR s src = some origin)
    (input : ByteRead p (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)) :
    let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 1).zeroExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (registerStep base i s dst value) := by
  let ready := put s .nextPC (fallPC base i)
  let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 1).zeroExtend 64
  have read := mapped_byte_load src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) input
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst true 1).run ready = _
    exact load_byte_result imm src dst _ read
  exact retire_at entry i atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

structure HalfRead (p : Placement) (s : Machine) (addr : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  dataProfile : ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  addressUnmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  ram : OrdinaryRead (view p s) s addr 2 (.Load .Data)
  aligned : addr.toNat % 2 = 0

theorem mapped_half_load {p : Placement} {s : Machine} (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (input : HalfRead p s (origin + imm.signExtend 64)) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 2 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 2)) s := by
  let addr := origin + imm.signExtend 64
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := input.dataProfile
  have low := RequestMessage.RISCV64.half_vmem_from_RAM status mode atStatus mprv input.user translation input.ram input.aligned
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 2).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      input.addressUnmasked,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr]

theorem load_half {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt i).scalar = .LOAD (imm, src, dst, true, 2))
    (known : decodeGPR s src = some origin)
    (input : HalfRead p (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)) :
    let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 2).zeroExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (registerStep base i s dst value) := by
  let ready := put s .nextPC (fallPC base i)
  let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 2).zeroExtend 64
  have read := mapped_half_load src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) input
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst true 2).run ready = _
    exact load_half_result imm src dst _ read
  exact retire_at entry i atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.NodesRecord.RISCV64
