import Proofs.Discv5PacketEncodeRISCV64Fetch
import Proofs.Discv5NodeAddRISCV64Data
import Proofs.Discv5NodeAddRISCV64Branch

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Bucket.RISCV64 (add_immediate)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {linked : LinkedImage}

def fallPC (linked : LinkedImage) (base : Address) (i : SiteIndex) : Address :=
  sitePC linked base i + BitVec.ofNat 64 (siteAt linked i).encoding.width

def registerStep (linked : LinkedImage) (base : Address) (i : SiteIndex) (t : Machine) (dst : regidx) (value : Address) : Machine :=
  put (assignGPR (put t .nextPC (fallPC linked base i)) dst value) .PC (fallPC linked base i)


theorem add_register_immediate {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready linked p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC linked base i))
    (src dst : regidx) (imm : BitVec 12) (value : Address)
    (op : (siteAt linked i).scalar = .ITYPE (imm, src, dst, .ADDI))
    (known : decodeGPR t src = some value) :
    BodyReplay linked base stop t [(t,siteAt linked i)]
      (registerStep linked base i t dst (value + imm.signExtend 64)) := by
  let prepared := put t .nextPC (fallPC linked base i)
  let update := assignGPR prepared dst (value + imm.signExtend 64)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_ITYPE imm src dst .ADDI).run prepared = _
    exact add_immediate imm src dst value (read_gpr_known _ _ _ input) (assignGPR_run _ _ _)
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem move_register {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready linked p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC linked base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt linked i).scalar = .RTYPE (src, .Regidx 0, dst, .ADD))
    (known : decodeGPR t src = some value) :
    BodyReplay linked base stop t [(t,siteAt linked i)] (registerStep linked base i t dst value) := by
  let prepared := put t .nextPC (fallPC linked base i)
  let update := assignGPR prepared dst value
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have zero : (rX_bits (.Regidx 0)).run prepared = .ok 0 prepared := rfl
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE src (.Regidx 0) dst .ADD).run prepared = _
    simp only [execute_RTYPE, run_bind, run_pure, zero, read_gpr_known _ _ _ input, assignGPR_run, RETIRE_SUCCESS, update]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (assignGPR prepared dst (0#64 + value)) = _
    rw [BitVec.zero_add]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem add_registers {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready linked p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC linked base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt linked i).scalar = .RTYPE (rhs, lhs, dst, .ADD))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) :
    BodyReplay linked base stop t [(t,siteAt linked i)] (registerStep linked base i t dst (left + right)) := by
  let prepared := put t .nextPC (fallPC linked base i)
  let update := assignGPR prepared dst (left + right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .ADD).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

structure WordRead (p : Placement) (s : Machine) (addr : Address) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  dataProfile : ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  addressUnmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  ram : OrdinaryRead (view p s) s addr 8 (.Load .Data)
  aligned : addr.toNat % 8 = 0

theorem mapped_word_load {p : Placement} {s : Machine} (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (input : WordRead p s (origin + imm.signExtend 64)) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := input.dataProfile
  have low := word_vmem_from_RAM status mode atStatus mprv input.user translation input.ram input.aligned
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      input.addressUnmasked,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr]

theorem load_dword {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready linked p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC linked base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt linked i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : decodeGPR s src = some origin)
    (input : WordRead p (put s .nextPC (fallPC linked base i)) (origin + imm.signExtend 64)) :
    let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    BodyReplay linked base stop s [(s,siteAt linked i)] (registerStep linked base i s dst value) := by
  let ready := put s .nextPC (fallPC linked base i)
  let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
  have read := mapped_word_load src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) input
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst false 8).run ready = _
    exact load_word_result imm src dst value read
  exact retire_at entry i atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.PacketEncode.RISCV64
