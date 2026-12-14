import ImportedProofs.Discv5ChallengeNew.RISCV64.BlockEffects

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (fetchGranules)

def protocolSite : Site := sites[34]'(by decide)
def lookupBranch : Site := sites[58]'(by decide)
def lookupLoad : Site := sites[59]'(by decide)
def returnSite : Site := sites[78]'(by decide)

private theorem protocol_member : protocolSite ∈ sites := List.getElem_mem (l := sites) (n := 34) _
private theorem branch_member : lookupBranch ∈ sites := List.getElem_mem (l := sites) (n := 58) _
private theorem load_member : lookupLoad ∈ sites := List.getElem_mem (l := sites) (n := 59) _
private theorem return_member : returnSite ∈ sites := List.getElem_mem (l := sites) (n := 78) _

def protocolUpper (s : CPU) : CPU := (s.advance 4).put 11 (s.pc - 4096#64)

theorem protocol_address (s : CPU) {base : Addr} (pc : s.pc = base + 96#64) :
    (run protocolSourceOps (protocolUpper s)).reg 11 = protocolAddress base := by
  rw [(protocolSource_effect _).1]
  simp (config := {decide := true}) only [protocolUpper, protocolAddress, reg_put, if_false, if_true, pc]
  bv_omega

theorem protocol_path {base : Addr} {s : CPU}
    (fit : base.toNat + 220 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 96#64) (loaded : WrapperLoaded base s.mem)
    (executable : s.mem.canExec base 220 = true) :
    LocalPath base s [protocolSite.instr] (fetchGranules s.pc 4) (protocolUpper s) := by
  have site : LocalSite base s protocolSite := LocalSite.of_loaded protocol_member pc fit alignment loaded executable
  have decoded : protocolSite.instr = .UTYPE ((-1 : BitVec 20), .Regidx 11, .AUIPC) := rfl
  have displacement : (((-1 : BitVec 20) ++ 0#12).signExtend 64) = -4096#64 := by decide
  have path := LocalPath.pcRelative site decoded (LocalPath.done (base := base))
  rw [displacement, ← BitVec.sub_eq_add_neg] at path
  simpa only [List.append_nil] using path

def branchInstruction : Instruction := ⟨.branch .eq 10 0 4, 2⟩
def loadInstruction : Instruction := ⟨.load .double 10 10 112, 2⟩

def lookupOut (s : CPU) : CPU :=
  if s.reg 10 = 0 then branchInstruction.step s else loadInstruction.step (branchInstruction.step s)

def lookupCode (s : CPU) : List instruction :=
  if s.reg 10 = 0 then [lookupBranch.instr] else [lookupBranch.instr, lookupLoad.instr]

def lookupAccess (s : CPU) : List Access :=
  fetchGranules s.pc 2 ++ if s.reg 10 = 0 then [] else
    fetchGranules (branchInstruction.step s).pc 2 ++ [.read (s.reg 10 + 112#64) .double]

private theorem branch_state (s : CPU) :
    branchInstruction.step s = if s.reg 10 = 0 then s.advance 4 else s.advance 2 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  change (if Branch.taken .eq (s.reg 10) (s.reg 0) then s.advance 4 else s.advance 2) = _
  rw [show s.reg 0 = 0 from zero]
  simp only [Branch.taken, beq_iff_eq]

theorem lookup_branch_pc (s : CPU) (h : s.reg 10 ≠ 0) :
    (branchInstruction.step s).pc = s.pc + 2#64 := by
  rw [branch_state, if_neg h]
  rfl

theorem lookup_effect (s : CPU) :
    (lookupOut s).pc = s.pc + 4#64 ∧
    (lookupOut s).reg 10 = (if s.reg 10 = 0 then 0 else s.mem.read64 (s.reg 10 + 112#64)) ∧
    (lookupOut s).mem = s.mem := by
  unfold lookupOut
  by_cases absent : s.reg 10 = 0
  · rw [if_pos absent, if_pos absent, branch_state, if_pos absent, reg_advance, absent]
    exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg absent, if_neg absent, branch_state, if_neg absent]
    simp (config := {decide := true}) [loadInstruction, Instruction.step, CPU.advance,
      reg_put, Width.load, BitVec.add_assoc]
    rfl

theorem lookup_path {base : Addr} {s : CPU}
    (fit : base.toNat + 220 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 172#64) (loaded : WrapperLoaded base s.mem)
    (executable : s.mem.canExec base 220 = true)
    (readable : s.reg 10 ≠ 0 → (Access.read (s.reg 10 + 112#64) .double).permitted s.mem = true) :
    LocalPath base s (lookupCode s) (lookupAccess s) (lookupOut s) := by
  have site : LocalSite base s lookupBranch := LocalSite.of_loaded branch_member pc fit alignment loaded executable
  have branch : scalarOp lookupBranch.instr = some branchInstruction.op := by decide
  have branchRight : ∀ a ∈ branchInstruction.op.accesses s, a.permitted s.mem = true := by
    intro a used
    simp [branchInstruction, Op.accesses] at used
  by_cases absent : s.reg 10 = 0
  · simp only [lookupCode, lookupAccess, lookupOut, if_pos absent, List.append_nil]
    have path := LocalPath.scalar site branch (by decide) branchRight LocalPath.done
    change LocalPath base s [lookupBranch.instr]
      (fetchGranules s.pc 2 ++ [] ++ []) (branchInstruction.step s) at path
    simpa only [List.append_nil] using path
  · let fell := branchInstruction.step s
    have afterPC : fell.pc = base + 174#64 := by
      rw [lookup_branch_pc s absent, pc, BitVec.add_assoc]
      rfl
    have branchMemory : fell.mem = s.mem := by
      change (branchInstruction.step s).mem = _
      rw [branch_state, if_neg absent]
      rfl
    have dataRegister : fell.reg 10 = s.reg 10 := by
      change (branchInstruction.step s).reg 10 = _
      rw [branch_state, if_neg absent]
      rfl
    have nextSite : LocalSite base fell lookupLoad :=
      LocalSite.of_loaded load_member afterPC fit alignment (branchMemory.symm ▸ loaded) (branchMemory.symm ▸ executable)
    have load : scalarOp lookupLoad.instr = some loadInstruction.op := by decide
    have loadRight : ∀ a ∈ loadInstruction.op.accesses fell, a.permitted fell.mem = true := by
      intro a used
      simp only [loadInstruction, Op.accesses, List.mem_singleton] at used
      rw [used, dataRegister, branchMemory]
      exact readable absent
    simp only [lookupCode, lookupAccess, lookupOut, if_neg absent]
    have path := LocalPath.scalar site branch (by decide) branchRight
      (LocalPath.scalar nextSite load (by decide) loadRight LocalPath.done)
    change LocalPath base s [lookupBranch.instr, lookupLoad.instr]
      (fetchGranules s.pc 2 ++ [] ++
        (fetchGranules fell.pc 2 ++ [.read (fell.reg 10 + 112#64) .double] ++ []))
      (loadInstruction.step fell) at path
    simpa only [List.append_nil, dataRegister] using path


theorem return_path {base : Addr} {s : CPU}
    (fit : base.toNat + 220 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 216#64) (loaded : WrapperLoaded base s.mem)
    (executable : s.mem.canExec base 220 = true) :
    LocalPath base s [returnSite.instr] (fetchGranules s.pc 2) ((⟨.ret, 2⟩ : Instruction).step s) := by
  have site : LocalSite base s returnSite := LocalSite.of_loaded return_member pc fit alignment loaded executable
  have ret : scalarOp returnSite.instr = some .ret := by decide
  have pure : ∀ a ∈ Op.accesses .ret s, a.permitted s.mem = true := by
    intro a used
    simp [Op.accesses] at used
  simpa only [Op.accesses, List.append_nil] using LocalPath.scalar site ret (by decide) pure LocalPath.done

end Discv5.ChallengeNew.RISCV64
