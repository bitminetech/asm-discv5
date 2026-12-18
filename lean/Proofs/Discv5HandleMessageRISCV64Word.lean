import Proofs.Discv5HandleMessageRISCV64Link

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result assignGPR
  assignGPR_nextPC assignGPR_run)

def storedWord (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (address value : Address) : Machine :=
  put (patchWord (put s .nextPC (fallPC base i)) (p.physical address) value) .PC (fallPC base i)

theorem store_dword {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)
      (p.physical (origin + imm.signExtend 64)))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) (fixed : i.val ≠ 44 := by decide) :
    let address := origin + imm.signExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (storedWord p base i s address value) := by
  let address := origin + imm.signExtend 64
  let ready := put s .nextPC (fallPC base i)
  let patched := patchWord ready (p.physical address) value
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src dst 8).run ready = _
    exact store_word_result src dst imm grant aligned ((decodeGPR_put_pc _ _ _).trans based)
      ((decodeGPR_put_pc _ _ _).trans loaded) rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := by
    unfold patched
    rw [word_regs]
    exact read_put _ _ _
  exact retire_at entry i atPC effect next fixed


open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (add_immediate put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_byte_result branchTaken)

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
    (input : ByteRead p (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)) (fixed : i.val ≠ 44 := by decide) :
    let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 1).zeroExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (registerStep base i s dst value) := by
  let ready := put s .nextPC (fallPC base i)
  let value := (mappedBytes (view p s) (origin + imm.signExtend 64) 1).zeroExtend 64
  have read := mapped_byte_load src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) input
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst true 1).run ready = _
    exact load_byte_result imm src dst _ read
  exact retire_at entry i atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed


end Discv5.HandleMessage.RISCV64
