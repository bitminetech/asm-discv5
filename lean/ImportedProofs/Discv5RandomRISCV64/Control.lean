import ImportedProofs.Discv5RandomRISCV64.Linear
import ImportedProofs.Discv5RandomRISCV64.Subtract

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.MsgFinish.RISCV64 (moveSite scalarSite)
open LeanRV64D

set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000

theorem single_local {linked : LinkedImage} {base : Addr} {s : CPU} {site : Site} {op : Op}
    (member : site ∈ sites linked)
    (position : s.pc = base + BitVec.ofNat 64 site.offset)
    (projection : scalarOp site.instr = some op)
    (valid : validOperands op = true)
    (allowed : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (fit : base.toNat + 156 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s [site] ((⟨op, site.encoding.width⟩ : Instruction).step s) := by
  obtain ⟨even,exec⟩ := localFetchPermissions member position fit align loaded executable
  have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
    rw [position,fetchWord member loaded]
    cases site.encoding <;> rfl
  exact .cons ⟨member,position,projection,even,exec,bits,valid,allowed⟩ (.nil _)

def guardState (s : CPU) : CPU := (⟨.branch .eq 19 0 90, 4⟩ : Instruction).step s

theorem guard_stage {linked : LinkedImage} {base : Addr} {s : CPU}
    (pc : s.pc = base + 34#64)
    (fit : base.toNat + 156 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s [guard] (guardState s) ∧
    (guardState s).pc = (if s.reg 19 = 0#64 then base + 124#64 else base + 38#64) ∧
    (guardState s).regs = s.regs ∧ (guardState s).mem = s.mem := by
  have member : guard ∈ sites linked := by simp only [sites,List.mem_cons]; tauto
  refine ⟨single_local member pc (by decide +kernel) (by decide +kernel)
    (fun _ h => False.elim (List.not_mem_nil h)) fit align loaded executable, ?_, ?_, ?_⟩
  all_goals
    by_cases z : s.regs[19] = 0#64 <;>
      simp (config := {decide := true}) [guardState, Instruction.step, Branch.taken, pc, z,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

def setLimit : Site := scalarSite 98 0x02000613 (.ITYPE (32, .Regidx 0, .Regidx 12, .ADDI))
def useRemaining : Site := moveSite 106 0x864e (.Regidx 12) (.Regidx 19)

def afterLimit (s : CPU) : CPU := (⟨.addi 12 0 32, 4⟩ : Instruction).step s
def afterClamp (s : CPU) : CPU := (⟨.branch .geu 19 12 6, 4⟩ : Instruction).step (afterLimit s)
def clamped (s : CPU) : CPU :=
  if (s.reg 19#5).toNat < 32 then (⟨.add 12 0 19, 2⟩ : Instruction).step (afterClamp s)
  else afterClamp s

theorem afterLimit_fields (s : CPU) :
    (afterLimit s).pc = s.pc + 4#64 ∧ (afterLimit s).reg 12#5 = 32#64 ∧
    (afterLimit s).reg 19#5 = s.reg 19#5 ∧ (afterLimit s).mem = s.mem := by
  change (s.advance 4).pc = _ ∧ ((s.advance 4).put 12 32).reg 12 = _ ∧
    ((s.advance 4).put 12 32).reg 19 = _ ∧ (s.advance 4).mem = _
  simp (config := {decide := true}) [reg_put]

theorem afterClamp_fields (s : CPU) :
    (afterClamp s).pc = (if (s.reg 19#5).toNat < 32 then s.pc + 8#64 else s.pc + 10#64) ∧
    (afterClamp s).regs = (afterLimit s).regs ∧ (afterClamp s).mem = s.mem := by
  obtain ⟨p, a, b, m⟩ := afterLimit_fields s
  have taken : Branch.taken .geu ((afterLimit s).reg 19#5) ((afterLimit s).reg 12#5) =
      !(decide ((s.reg 19#5).toNat < 32)) := by
    rw [a,b]
    simp only [Branch.taken, BitVec.ult_eq_decide]
    rfl
  have eq : afterClamp s = (if Branch.taken .geu ((afterLimit s).reg 19#5) ((afterLimit s).reg 12#5)
      then {(afterLimit s) with pc := (afterLimit s).pc + 6#64}
      else (afterLimit s).advance 4) := rfl
  rw [eq,taken]
  by_cases small : (s.reg 19#5).toNat < 32 <;>
    simp [small,p,m,Crypto.RISCV64.CPU.advance,BitVec.add_assoc]

theorem clamped_fields (s : CPU) :
    (clamped s).pc = s.pc + 10#64 ∧
    (clamped s).reg 12#5 = BitVec.ofNat 64 (min (s.reg 19#5).toNat 32) ∧
    (clamped s).reg 19#5 = s.reg 19#5 ∧ (clamped s).mem = s.mem := by
  obtain ⟨_, a, b, _⟩ := afterLimit_fields s
  obtain ⟨p, regs, mem⟩ := afterClamp_fields s
  have ha : (afterClamp s).reg 12#5 = 32#64 :=
    (congrArg (fun regs => ({s with regs := regs} : CPU).reg 12) regs).trans a
  have hb : (afterClamp s).reg 19#5 = s.reg 19#5 :=
    (congrArg (fun regs => ({s with regs := regs} : CPU).reg 19) regs).trans b
  unfold clamped
  by_cases small : (s.reg 19#5).toNat < 32
  · rw [if_pos small, Nat.min_eq_left (by omega : (s.reg 19#5).toNat ≤ 32), BitVec.ofNat_toNat]
    change (afterClamp s).pc + 2#64 = _ ∧
      (((afterClamp s).advance 2).put 12 (0#64 + (afterClamp s).reg 19)).reg 12 = _ ∧
      (((afterClamp s).advance 2).put 12 (0#64 + (afterClamp s).reg 19)).reg 19 = _ ∧
      (afterClamp s).mem = _
    rw [p,if_pos small,BitVec.add_assoc]
    simpa (config := {decide := true}) [reg_put] using (And.intro hb (And.intro hb mem))
  · rw [if_neg small, Nat.min_eq_right (by omega : 32 ≤ (s.reg 19#5).toNat)]
    exact ⟨p.trans (if_neg small),ha,hb,mem⟩

theorem LogicalLocalPath.append {linked : LinkedImage} {base : Addr}
    {s mid out : CPU} {xs ys : List Site}
    (first : LogicalLocalPath linked base s xs mid) (second : LogicalLocalPath linked base mid ys out) :
    LogicalLocalPath linked base s (xs ++ ys) out := by
  induction first with
  | nil => exact second
  | cons site _ ih => exact .cons site (ih second)

def clampSites (s : CPU) : List Site := [setLimit,clampBranch] ++
  if (s.reg 19#5).toNat < 32 then [useRemaining] else []

theorem clamp_stage {linked : LinkedImage} {base : Addr} {s : CPU}
    (pc : s.pc = base + 98#64)
    (fit : base.toNat + 156 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s (clampSites s) (clamped s) ∧ (clamped s).pc = base + 108#64 := by
  have limitMember : setLimit ∈ sites linked := by simp only [sites,List.mem_cons,setLimit]; tauto
  have limit : LogicalLocalPath linked base s [setLimit] (afterLimit s) :=
    single_local limitMember pc (by decide +kernel) (by decide +kernel)
      (fun _ h => False.elim (List.not_mem_nil h)) fit align loaded executable
  obtain ⟨atBranch,_,_,hmem⟩ := afterLimit_fields s
  have branchPC : (afterLimit s).pc = base + BitVec.ofNat 64 clampBranch.offset := by
    rw [atBranch,pc,BitVec.add_assoc]
    rfl
  have branchMember : clampBranch ∈ sites linked := by simp only [sites,List.mem_cons]; tauto
  have branch : LogicalLocalPath linked base (afterLimit s) [clampBranch] (afterClamp s) :=
    single_local branchMember branchPC (by decide +kernel) (by decide +kernel)
      (fun _ h => False.elim (List.not_mem_nil h)) fit align (hmem.symm ▸ loaded) (hmem.symm ▸ executable)
  constructor
  · have headPath := limit.append branch
    unfold clampSites clamped
    by_cases small : (s.reg 19#5).toNat < 32
    · rw [if_pos small,if_pos small]
      obtain ⟨movePC,_,moveMem⟩ := afterClamp_fields s
      have position : (afterClamp s).pc = base + BitVec.ofNat 64 useRemaining.offset := by
        rw [movePC,if_pos small,pc,BitVec.add_assoc]
        rfl
      have moveMember : useRemaining ∈ sites linked := by simp only [sites,List.mem_cons,useRemaining]; tauto
      exact headPath.append (single_local moveMember position (by decide +kernel) (by decide +kernel)
        (fun _ h => False.elim (List.not_mem_nil h)) fit align (moveMem.symm ▸ loaded) (moveMem.symm ▸ executable))
    · rw [if_neg small,if_neg small,List.append_nil]
      exact headPath
  · rw [(clamped_fields s).1,pc,BitVec.add_assoc]
    rfl

def advanceDestination : Site := moveSite 120 0x892a (.Regidx 18) (.Regidx 10)
def destinationNext (s : CPU) : CPU := (⟨.add 18 0 10,2⟩ : Instruction).step s
def jumpToGuard (s : CPU) : CPU := (⟨.jump (-88),2⟩ : Instruction).step (destinationNext s)

theorem resume_stage {linked : LinkedImage} {base : Addr} {s : CPU}
    (pc : s.pc = base + 120#64)
    (fit : base.toNat + 156 ≤ 2^64) (align : base.toNat % 4 = 0)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base 156 = true) :
    LogicalLocalPath linked base s [advanceDestination,loopBranch] (jumpToGuard s) ∧
    (jumpToGuard s).pc = base + 34#64 ∧ (jumpToGuard s).reg 18#5 = s.reg 10#5 ∧
    (jumpToGuard s).mem = s.mem := by
  have moveMember : advanceDestination ∈ sites linked := by simp only [sites,List.mem_cons,advanceDestination]; tauto
  have jumpMember : loopBranch ∈ sites linked := by simp only [sites,List.mem_cons]; tauto
  have move : LogicalLocalPath linked base s [advanceDestination] (destinationNext s) :=
    single_local moveMember pc (by decide +kernel) (by decide +kernel)
      (fun _ h => False.elim (List.not_mem_nil h)) fit align loaded executable
  have nextPC : (destinationNext s).pc = base + BitVec.ofNat 64 loopBranch.offset := by
    change s.pc + 2#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have projected : scalarOp loopBranch.instr = some (.jump (-88#64)) := by decide +kernel
  have valid : validOperands (.jump (-88#64)) = true := by decide +kernel
  have loadBack : WrapperLoaded linked base (destinationNext s).mem := loaded
  have execBack : (destinationNext s).mem.canExec base 156 = true := executable
  have allowed : ∀ a ∈ (Op.jump (-88#64)).accesses (destinationNext s), a.permitted (destinationNext s).mem = true :=
    fun _ h => False.elim (List.not_mem_nil h)
  have back := @single_local linked base (destinationNext s) loopBranch (.jump (-88#64))
    jumpMember nextPC projected valid allowed fit align loadBack execBack
  change LogicalLocalPath linked base (destinationNext s) [loopBranch] (jumpToGuard s) at back
  refine ⟨move.append back, ?_, ?_, ?_⟩
  · change s.pc + 2#64 + (-88#64) = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · have moved : (destinationNext s).reg 18#5 = s.reg 10#5 := by
      change ((s.advance 2).put 18#5 (0#64 + s.reg 10#5)).reg 18#5 = s.reg 10#5
      simp (config := {decide := true}) [reg_put]
    have equalRegs : (jumpToGuard s).regs = (destinationNext s).regs := rfl
    unfold Crypto.RISCV64.CPU.reg at moved ⊢
    rw [equalRegs]
    exact moved

  · simp only [jumpToGuard, Instruction.step, destinationNext]
    rfl

end Discv5.Random.RISCV64
