import Proofs.Discv5RequestsResendRISCV64Advance

namespace Discv5.RequestsResend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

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

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : SiteIndex := if markerJump v then 49 else 25

private theorem byteTest : ∀ v : BitVec 8, branchTaken .BNE (v.zeroExtend 64) 1 = markerJump v := by
  decide +kernel

def markerTrace (base slot : Address) :=
  [observe (sitePC base 22) (siteAt 22) (slot+124#64),mark base 23,mark base 24]

def marked (base : Address) (v : BitVec 8) (s : Machine) :=
  let t := advanceData s (sitePC base 23) .x5 (v.zeroExtend 64)
  branchState (advanceData t (sitePC base 24) .x17 1) (sitePC base (markerTarget v))

theorem marker_run {p : Placement} {s : Machine} {base stop slot : Address} {v : BitVec 8}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg : s.regs.get? .x18 = some slot)
    (grant : ByteRead p (put s .nextPC (fallPC base 22)) (slot+124#64))
    (word : mappedBytes (view p s) (slot+124#64) 1 = v) :
    BodyReplay base stop s (markerTrace base slot) (marked base v s) ∧
      Kept s (marked base v s) := by
  let t := advanceData s (sitePC base 23) .x5 (v.zeroExtend 64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 22) (siteAt 22) (slot+124#64)] t := by
    have addr : effectiveAddress s (siteAt 22) = slot+124#64 := by
      change (s.regs.get? .x18).getD 0 + 124#64 = _
      rw [arg]
      rfl
    have path := load_byte (region _ (.refl s) rfl) 22 pc (.Regidx 18) (.Regidx 5)
      124 slot rfl arg grant
    dsimp only at path
    rw [observed,addr,show (124 : BitVec 12).signExtend 64 = 124#64 from rfl,word,
      registerStep,fallPC,pc_add _ 22 23 _ rfl] at path
    exact path
  have h : t.regs.get? .x5 = some (v.zeroExtend 64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  let u := advanceData t (sitePC base 24) .x17 1
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have d : BodyReplay base stop t [mark base 23] u := by
    have run := add_register_immediate (region _ kt rfl) 23 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some (v.zeroExtend 64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 24 + (80 : BitVec 13).signExtend 64 = sitePC base 49 :=
    pc_add base 24 49 _ rfl
  have fall : fallPC base 24 = sitePC base 25 := pc_add base 24 25 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 24) rfl) rfl
  have path := branch_register (region u ku rfl) 24 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 80 .BNE rfl (v.zeroExtend 64) 1 left right
    (by rw [edge]; exact site_even next 49)
  dsimp only at path
  rw [edge,fall,byteTest] at path
  refine ⟨a.append (d.append ?_),kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold marked markerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.RequestsResend.RISCV64
