import Proofs.Discv5CandidateInsertX86_64FindPost
import Proofs.Discv5CandidateInsertX86_64Compute
import Proofs.Discv5CandidateInsertX86_64EqualBranch

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

structure FindBranched (initial s : Cpu) (found : Bool) : Prop where
  cursor : Cursor initial (if found then 64 else 22) s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial

def findBranchTrace (s : Cpu) : List Access := [event s.rip 20, event s.rip 21]

theorem findBranch {a : Authority} {initial entered s : Cpu} (entry : Entry a initial)
    (start : FindReturned initial entered s) :
    ∃ t, Replay initial.rip (continuation initial) s (findBranchTrace initial) t ∧
      FindBranched initial t (s.regs.rax != 0#64) := by
  let u := retire 20 s
  have same : instructionAt 20 = instructionAt 15 := by decide +kernel
  have effect : Effect s u s.regs (s.rip + 3#64) ∧ u.flags.zf = (s.regs.rax == 0#64) := by
    simpa only [u, retire, same] using checkResult s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 21 := start.cursor.pc ▸ site_add _ 20 21 3 (by decide)
  have obs : observe s (instructionAt 20) = event initial.rip 20 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p20 := effect.1.atSite entry start.cursor rfl dst obs
  by_cases zero : s.regs.rax = 0#64
  · have p21 := p20.2.branchLongAt (j := 22) entry .ne 156 false rfl (by change (!u.flags.zf) = _; simp [effect.2, zero]) (by decide)
    refine ⟨_, p20.1.append p21.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [zero] using p21.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
  · have p21 := p20.2.branchLongAt (j := 64) entry .ne 156 true rfl (by change (!u.flags.zf) = _; simp [effect.2, zero]) (by decide)
    refine ⟨_, p20.1.append p21.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [zero] using p21.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg

end Discv5.CandidateInsert.X86_64
