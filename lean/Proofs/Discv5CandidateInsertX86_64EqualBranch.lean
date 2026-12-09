import Proofs.Discv5CandidateInsertX86_64EqualPost
import Proofs.Discv5CandidateInsertX86_64Compute

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

def equalBranchTrace (s : Cpu) : List Access := [event s.rip 15, event s.rip 16]

structure EqualBranched (initial s : Cpu) (same : Bool) : Prop where
  cursor : Cursor initial (if same then 64 else 17) s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial

theorem equalBranch {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : EqualReturned initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (equalBranchTrace initial) t ∧
      EqualBranched initial t (decide (identifier initial.mem (localId initial) = identifier initial.mem (node initial))) := by
  let u := retire 15 s
  have effect := checkResult s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 16 := start.cursor.pc ▸ site_add _ 15 16 3 (by decide)
  have obs : observe s (instructionAt 15) = event initial.rip 15 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p15 := effect.1.atSite entry start.cursor rfl dst obs
  have zf : u.flags.zf = decide (identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial)) := by
    rw [effect.2, start.value]
    by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial) <;> simp [same]
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · have p16 := p15.2.branchLongAt (j := 64) entry .ne 176 true rfl (by change (!u.flags.zf) = _; simp [zf, same]) (by decide)
    refine ⟨_, p15.1.append p16.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [same] using p16.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
  · have p16 := p15.2.branchLongAt (j := 17) entry .ne 176 false rfl (by change (!u.flags.zf) = _; simp [zf, same]) (by decide)
    refine ⟨_, p15.1.append p16.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [same] using p16.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg

end Discv5.CandidateInsert.X86_64
