import Proofs.Discv5NodeAddRISCV64FitsFlowRegisters

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64
  (regNumber decodeGPR assignGPR assignGPR_nextPC decodeGPR_put_pc JumpAligned branch_form jal_form jalr_form
    ScalarRead load_base_present load_word_result load_byte_result)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- A body instruction changes only its architectural destination and next PC.
The source argument here already includes the prepared fall-through PC. -/
structure FitsBodyEffect (s t : Machine) (site : Site) : Prop where
  memory : t.mem = s.mem
  unchanged : ∀ r, (∀ dst, scalarDestination site.scalar = some dst → regNumber r ≠ regNumber dst) →
    decodeGPR t r = decodeGPR s r
  aligned : ∀ dst, scalarDestination site.scalar = some dst → site.offset ≠ 36 → FitsRegistersAligned s site.offset → fitsAssignedAlignment site = true →
    ((decodeGPR t dst).getD 0).toNat % 8 = 0

private theorem no_store_after_context {site : Site}
    (mem : site ∈ Discv5.IPFits.RISCV64.sites) (body : 40 ≤ site.offset) :
    (match site.scalar with | .STORE _ => false | _ => true) = true := by
  have all : Discv5.IPFits.RISCV64.sites.all (fun s =>
      !(decide (40 ≤ s.offset)) || (match s.scalar with | .STORE _ => false | _ => true)) = true := by decide +kernel
  simpa only [decide_eq_true body, Bool.not_true, Bool.false_or] using List.all_eq_true.mp all site mem

private theorem assign_memory (s : Machine) (dst : regidx) (value : Address) :
    (assignGPR s dst value).mem = s.mem := by
  cases dst with
  | Regidx n => split_gpr n <;> rfl

private theorem assigned_effect {s t : Machine} {site : Site} {dst : regidx} {value : Address}
    (destination : scalarDestination site.scalar = some dst)
    (actual : t = assignGPR s dst value)
    (aligned : site.offset ≠ 36 → FitsRegistersAligned s site.offset → fitsAssignedAlignment site = true → ((decodeGPR t dst).getD 0).toNat % 8 = 0) :
    FitsBodyEffect s t site := by
  refine ⟨by rw [actual]; exact assign_memory s dst value,?_,?_⟩
  · intro r fixed
    rw [actual]
    exact decodeGPR_assign_other (fixed dst destination)
  · intro out known late alignment condition
    have same := Option.some.inj (destination.symm.trans known)
    subst out
    exact aligned late alignment condition

def FitsInstructionPC (site : Site) (s t : Machine) (pc fall : Address) : Prop :=
  match site.scalar with
  | .BTYPE (imm,_,_,_) =>
      t.regs.get? .nextPC = some fall ∨ t.regs.get? .nextPC = some (pc + imm.signExtend 64)
  | .JAL (imm,_) => t.regs.get? .nextPC = some (pc + imm.signExtend 64)
  | .JALR (imm,src,_) => ∃ v, decodeGPR s src = some v ∧
      t.regs.get? .nextPC = some (Sail.BitVec.update (v + imm.signExtend 64) 0 0#1)
  | _ => t.regs.get? .nextPC = some fall

theorem read_only_scalar_effect {p : Placement} {initial s t : Machine} {base pc fall : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {site : Site} (supported : ScalarSupported site.scalar)
    (noStore : (match site.scalar with | .STORE _ => false | _ => true) = true)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (loans : ScalarLoans p initial s pc site.scalar)
    (effect : (executeScalar site.scalar).run s = .ok (.Retire_Success ()) t) :
    FitsBodyEffect s t site ∧ FitsInstructionPC site s t pc fall := by
  cases op : site.scalar <;> rw [op] at effect supported loans noStore <;> try contradiction
  case ITYPE args =>
    rcases args with ⟨imm,src,dst,kind⟩
    obtain ⟨value,actual⟩ := immediate_form effect
    refine ⟨assigned_effect (by rw [op]; rfl) actual ?_,?_⟩
    · intro _ alignment checked
      cases kind <;> simp only [fitsAssignedAlignment,op] at checked <;> try contradiction
      have parts := Bool.and_eq_true_iff.mp checked
      exact decodeGPR_after_addi (alignment src parts.1) (by simpa using parts.2) effect
    · rw [FitsInstructionPC,op]
      change t.regs.get? .nextPC = some fall
      rw [actual,assignGPR_nextPC]
      exact atNext
  case RTYPE args =>
    rcases args with ⟨rhs,lhs,dst,kind⟩
    obtain ⟨value,actual⟩ := register_binary_form effect
    refine ⟨assigned_effect (by rw [op]; rfl) actual ?_,?_⟩
    · intro _ alignment checked
      cases kind <;> simp only [fitsAssignedAlignment,op] at checked <;> try contradiction
      have parts := Bool.and_eq_true_iff.mp checked
      exact decodeGPR_after_add (alignment lhs parts.1) (alignment rhs parts.2) effect
    · rw [FitsInstructionPC,op]
      change t.regs.get? .nextPC = some fall
      rw [actual,assignGPR_nextPC]
      exact atNext
  case SHIFTIOP args =>
    rcases args with ⟨shift,src,dst,kind⟩
    obtain ⟨value,actual⟩ := shift_immediate_form effect
    refine ⟨assigned_effect (by rw [op]; rfl) actual (by simp [fitsAssignedAlignment,op]),?_⟩
    rw [FitsInstructionPC,op]
    change t.regs.get? .nextPC = some fall
    rw [actual,assignGPR_nextPC]
    exact atNext
  case UTYPE args =>
    rcases args with ⟨imm,dst,kind⟩
    cases kind <;> try contradiction
    obtain ⟨value,actual⟩ := lui_form effect
    refine ⟨assigned_effect (by rw [op]; rfl) actual (fun _ _ _ => decodeGPR_after_lui effect),?_⟩
    rw [FitsInstructionPC,op]
    change t.regs.get? .nextPC = some fall
    rw [actual,assignGPR_nextPC]
    exact atNext
  case BTYPE args =>
    rcases args with ⟨imm,rhs,lhs,kind⟩
    have zca := (entry.platform.profile s frame.1.1).1
    obtain ⟨_,_,_,_,actual⟩ := branch_form atPC loans.jump zca effect
    rw [actual]
    split
    · refine ⟨⟨rfl,fun r _ => decodeGPR_put_pc _ _ _,by simp [op,scalarDestination,Discv5.SetEndpoint.RISCV64.scalarDst]⟩,?_⟩
      rw [FitsInstructionPC,op]
      exact .inr (read_put _ _ _)
    · refine ⟨⟨rfl,fun _ _ => rfl,by simp [op,scalarDestination,Discv5.SetEndpoint.RISCV64.scalarDst]⟩,?_⟩
      rw [FitsInstructionPC,op]
      exact .inl atNext
  case JAL args =>
    rcases args with ⟨imm,dst⟩
    have zca := (entry.platform.profile s frame.1.1).1
    have actual := jal_form atPC atNext loans.jump zca effect
    have store : FitsBodyEffect (put s .nextPC (pc + imm.signExtend 64)) t site :=
      assigned_effect (by rw [op]; rfl) actual (by simp [fitsAssignedAlignment,op])
    refine ⟨⟨store.memory,fun r apart => (store.unchanged r apart).trans (decodeGPR_put_pc _ _ _),(fun r dst late aligned shape => store.aligned r dst late
      (fun k tracked => by rw [decodeGPR_put_pc]; exact aligned k tracked) shape)⟩,?_⟩
    rw [FitsInstructionPC,op,actual,assignGPR_nextPC,read_put]
  case JALR args =>
    rcases args with ⟨imm,src,dst⟩
    obtain ⟨zca,elp⟩ := entry.platform.profile s frame.1.1
    obtain ⟨address,value,actual⟩ := jalr_form atNext zca elp effect
    have store : FitsBodyEffect (put s .nextPC (Sail.BitVec.update (address + imm.signExtend 64) 0 0#1)) t site :=
      assigned_effect (by rw [op]; rfl) actual (by simp [fitsAssignedAlignment,op])
    refine ⟨⟨store.memory,fun r apart => (store.unchanged r apart).trans (decodeGPR_put_pc _ _ _),(fun r dst late aligned shape => store.aligned r dst late
      (fun k tracked => by rw [decodeGPR_put_pc]; exact aligned k tracked) shape)⟩,?_⟩
    rw [FitsInstructionPC,op,actual,assignGPR_nextPC,read_put]
    exact ⟨address,value,rfl⟩
  case LOAD args =>
    rcases args with ⟨imm,src,dst,z,w⟩
    have anyWidth : ∃ value, t = assignGPR s dst value := by
      rcases supported with ⟨_,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · obtain ⟨a,reg⟩ := load_base_present src dst imm false (.inr rfl) effect
        have seen : ScalarRead s (.LOAD (imm,src,dst,false,8)) = some (a + imm.signExtend 64,8) := by
          simp only [ScalarRead,reg,Option.map_some]; rfl
        have expected := load_word_result imm src dst _ (mapped_word_load entry frame.1 src a imm reg
          (loans.read _ _ seen) (loans.readAligned _ seen))
        exact ⟨_,(EStateM.Result.ok.inj (effect.symm.trans expected)).2⟩
      · obtain ⟨a,reg⟩ := load_base_present src dst imm true (.inl rfl) effect
        have seen : ScalarRead s (.LOAD (imm,src,dst,true,1)) = some (a + imm.signExtend 64,1) := by
          simp only [ScalarRead,reg,Option.map_some]; rfl
        have expected := load_byte_result imm src dst _ (mapped_byte_load entry frame.1 src a imm reg
          (loans.read _ _ seen))
        exact ⟨_,(EStateM.Result.ok.inj (effect.symm.trans expected)).2⟩
    obtain ⟨value,actual⟩ := anyWidth
    refine ⟨assigned_effect (by rw [op]; rfl) actual ?_,?_⟩
    · intro late _ impossible
      have later : (site.offset == 36) = false := by simp [late]
      simp only [fitsAssignedAlignment,op] at impossible
      split at impossible <;> simp_all

    · rw [FitsInstructionPC,op]
      change t.regs.get? .nextPC = some fall
      rw [actual,assignGPR_nextPC]
      exact atNext

theorem fits_flow_retired {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {site : Site} (body : 40 ≤ site.offset) (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (aligned : FitsRegistersAligned s site.offset)
    (pc : s.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.IPFits.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (grant : EventGranted p initial base (Discv5.IPFits.RISCV64.observed s
      (childPC base .fits + BitVec.ofNat 64 site.offset) site)) :
    let addr := childPC base .fits + BitVec.ofNat 64 site.offset
    let fall := addr + BitVec.ofNat 64 site.encoding.width
    let before := put s .nextPC fall
    ∃ exec target, t = put exec .PC target ∧ exec.regs.get? .nextPC = some target ∧
      (executeScalar site.scalar).run before = .ok (.Retire_Success ()) exec ∧
      FitsBodyEffect before exec site ∧ FitsInstructionPC site before exec addr fall := by
  let addr := childPC base .fits + BitVec.ofNat 64 site.offset
  let fall := addr + BitVec.ofNat 64 site.encoding.width
  let before := put s .nextPC fall
  obtain ⟨supported,imm,even,_,_⟩ := fits_shape member
  have baseAlign := fits_alignment entry
  have pcEven : addr.toNat % 2 = 0 :=
    Discv5.SetEndpoint.RISCV64.aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jumps := jump_aligned addr _ pcEven imm
  have dataAlign := fits_local_alignment member aligned addr
  have loans := observed_loans (s := before) (site := site) (readRegister := Discv5.IPFits.RISCV64.datum s)
    (fun _ => fits_address member s) (fun _ piece _ known => fits_known member piece known)
    grant dataAlign jumps
  have actual : (retireScalar site.encoding.width (executeScalar site.scalar)).run s = .ok true t := by
    simpa only [retireScalar,Discv5.IPFits.RISCV64.retireDecoded,Discv5.IPFits.RISCV64.scalar_of_site member] using retired
  obtain ⟨exec,target,effect,atTarget,finish⟩ := successful_scalar_retirement pc actual
  have prepare : Frame p initial before := frame.put .nextPC _ rfl
  have same : before.regs.get? .PC = some addr := (read_put_other _ _ _ _ (by decide)).trans pc
  exact ⟨exec,target,finish,atTarget,effect,read_only_scalar_effect entry prepare (fits_shape member).1 (no_store_after_context member body) same
    (read_put _ _ _) loans effect⟩

theorem FitsBodyEffect.successor_aligned {s t : Machine} {site : Site} {off : Nat}
    (effect : FitsBodyEffect s t site) (mem : site ∈ Discv5.IPFits.RISCV64.sites)
    (late : site.offset ≠ 36) (before : FitsRegistersAligned s site.offset) (next : off ∈ fitsSuccessors site) :
    FitsRegistersAligned t off := by
  intro r wanted
  have bound : regNumber r < 32 := by
    cases r with
    | Regidx n => exact n.isLt
  have verified := fits_successor_alignment mem next bound wanted
  cases dst : scalarDestination site.scalar with
  | none =>
    rw [effect.unchanged r (by simp [dst])]
    apply before r
    simpa only [fitsOutputAlignment,dst] using verified
  | some target =>
    by_cases equal : regNumber r = regNumber target
    · have same : r = target := by
        cases r with
        | Regidx x =>
          cases target with
          | Regidx y => exact congrArg regidx.Regidx (BitVec.eq_of_toNat_eq equal)
      subst r
      exact effect.aligned target dst late before (by simpa [fitsOutputAlignment,dst] using verified)
    · have fixed : ∀ d, scalarDestination site.scalar = some d → regNumber r ≠ regNumber d := by
        intro d seen
        cases Option.some.inj (dst.symm.trans seen)
        exact equal
      rw [effect.unchanged r fixed]
      exact before r (by simpa [fitsOutputAlignment,dst,Ne.symm equal] using verified)

end Discv5.NodeAdd.RISCV64
