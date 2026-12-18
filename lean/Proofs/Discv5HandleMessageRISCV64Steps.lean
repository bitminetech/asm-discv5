import Proofs.Discv5HandleMessageRISCV64Saved
import Proofs.Discv5NodeAddRISCV64Data
import Proofs.Discv5NodeAddRISCV64Branch

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.Bucket.RISCV64 (add_immediate put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_nextPC assignGPR_run load_word_result word_vmem_from_RAM branchTaken)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def fallPC (base : Address) (i : SiteIndex) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def registerStep (base : Address) (i : SiteIndex) (t : Machine) (dst : regidx) (value : Address) : Machine :=
  put (assignGPR (put t .nextPC (fallPC base i)) dst value) .PC (fallPC base i)


theorem kept_put {s t : Machine} (frame : Kept s t) (r : Register) (v : RegisterType r)
    (allow : volatile r = true) : Kept s (put t r v) := by
  refine frame.trans ⟨?_,rfl,rfl,rfl,rfl⟩
  intro other kept
  apply read_put_other
  intro eq
  subst other
  simp [allow] at kept

theorem add_register_immediate {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (value : Address)
    (op : (siteAt i).scalar = .ITYPE (imm, src, dst, .ADDI))
    (known : decodeGPR t src = some value) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)]
      (registerStep base i t dst (value + imm.signExtend 64)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value + imm.signExtend 64)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_ITYPE imm src dst .ADDI).run prepared = _
    exact add_immediate imm src dst value (read_gpr_known _ _ _ input) (assignGPR_run _ _ _)
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed

theorem move_register {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .RTYPE (src, .Regidx 0, dst, .ADD))
    (known : decodeGPR t src = some value) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)] (registerStep base i t dst value) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst value
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have zero : (rX_bits (.Regidx 0)).run prepared = .ok 0 prepared := rfl
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE src (.Regidx 0) dst .ADD).run prepared = _
    simp only [execute_RTYPE, run_bind, run_pure, zero, read_gpr_known _ _ _ input, assignGPR_run, RETIRE_SUCCESS, update]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (assignGPR prepared dst (0#64 + value)) = _
    rw [BitVec.zero_add]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed

theorem add_registers {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt i).scalar = .RTYPE (rhs, lhs, dst, .ADD))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)] (registerStep base i t dst (left + right)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (left + right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .ADD).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed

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
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : decodeGPR s src = some origin)
    (input : WordRead p (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)) (fixed : i.val ≠ 44 := by decide) :
    let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (registerStep base i s dst value) := by
  let ready := put s .nextPC (fallPC base i)
  let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
  have read := mapped_word_load src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) input
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst false 8).run ready = _
    exact load_word_result imm src dst value read
  exact retire_at entry i atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _)) fixed

theorem branch_register {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base i)) =
      .ok true (put s .nextPC (fallPC base i)))
    (lhs rhs : regidx) (imm : BitVec 13) (test : bop)
    (op : (siteAt i).scalar = .BTYPE (imm, rhs, lhs, test))
    (a b : Address) (left : decodeGPR s lhs = some a) (right : decodeGPR s rhs = some b)
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) (fixed : i.val ≠ 44 := by decide) :
    let selected := if branchTaken test a b then sitePC base i + imm.signExtend 64 else fallPC base i
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (branchState s selected) := by
  dsimp only
  let ready := put s .nextPC (fallPC base i)
  let target := sitePC base i + imm.signExtend 64
  let selected : Address := if branchTaken test a b then target else fallPC base i
  have pc' : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have ra := read_gpr_known ready lhs a ((decodeGPR_put_pc _ _ _).trans left)
  have rb := read_gpr_known ready rhs b ((decodeGPR_put_pc _ _ _).trans right)
  have jump := permit_jump ready target aligned zca
  change (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready = _ at jump
  have effect : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC selected) := by
    rw [op]
    change (execute_BTYPE imm rhs lhs test).run ready = _
    have fall : ready = put s .nextPC (fallPC base i) := rfl
    have jumpEffect := jump.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC base i) target))
    cases test <;>
      simp only [execute_BTYPE, run_bind, ra, rb, run_pure, selected, branchTaken] <;>
      split <;> first | rfl | simpa only [run_bind, run_read ready .PC _ pc'] using jumpEffect
  exact retire_at entry i atPC effect (read_put _ _ _) fixed

end Discv5.HandleMessage.RISCV64
