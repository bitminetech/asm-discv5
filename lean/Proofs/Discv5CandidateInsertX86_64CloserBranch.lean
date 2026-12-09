import Proofs.Discv5CandidateInsertX86_64CloserPost
import Proofs.Discv5CandidateInsertX86_64Compute

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

def closerBranchTrace (s : Cpu) : List Access := [event s.rip 31, event s.rip 32]

theorem closerBranch {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (start : CloserReturned initial s index) :
    ∃ t, Replay initial.rip (continuation initial) s (closerBranchTrace initial) t ∧
      ScanState initial t (if s.regs.rax != 0#64 then 35 else 33) index := by
  let u := retire 31 s
  have same : instructionAt 31 = instructionAt 15 := by decide +kernel
  have effect : Effect s u s.regs (s.rip + 3#64) ∧ u.flags.zf = (s.regs.rax == 0#64) := by
    simpa only [u, retire, same] using checkResult s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 32 := start.cursor.pc ▸ site_add _ 31 32 3 (by decide)
  have obs : observe s (instructionAt 31) = event initial.rip 31 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p31 := effect.1.atSite entry start.cursor rfl dst obs
  by_cases zero : s.regs.rax = 0#64
  · have p32 := p31.2.branchAt (j := 33) entry .ne 5 false rfl (by change (!u.flags.zf) = _; simp [effect.2, zero]) (by decide)
    refine ⟨_, p31.1.append p32.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [zero] using p32.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg
  · have p32 := p31.2.branchAt (j := 35) entry .ne 5 true rfl (by change (!u.flags.zf) = _; simp [effect.2, zero]) (by decide)
    refine ⟨_, p31.1.append p32.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [zero] using p32.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg

def scanAdvanceTrace (s : Cpu) : List Access := [event s.rip 33, event s.rip 34]

theorem scanAdvance {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (start : ScanState initial s 33 index) :
    ∃ t, Replay initial.rip (continuation initial) s (scanAdvanceTrace initial) t ∧
      ScanState initial t 24 (index + 1) := by
  let u := retire 33 s
  have same : instructionAt 33 = Discv5.CandidateFind.X86_64.instructionAt 20 := by decide +kernel
  have old := Discv5.CandidateFind.X86_64.nextIndex s start.cursor.live
  have effect : Effect s u {s.regs with r12 := s.regs.r12 + 1} (s.rip + 3#64) := by
    have stepEq : u = Discv5.CandidateFind.X86_64.retire 20 s := by
      simp only [u, retire, Discv5.CandidateFind.X86_64.retire, same]
    rw [stepEq]
    exact ⟨old.regs, old.pc, old.mem, old.ambientEq⟩
  have dst : s.rip + 3#64 = sitePC initial.rip 34 := start.cursor.pc ▸ site_add _ 33 34 3 (by decide)
  have obs : observe s (instructionAt 33) = event initial.rip 33 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p33 := effect.atSite entry start.cursor rfl dst obs
  have p34 := p33.2.jumpAt (j := 24) entry (-35) rfl (by decide)
  refine ⟨_, p33.1.append p34.1, p34.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact effect.regs.symm ▸ start.stackPtr
  · exact effect.regs.symm ▸ start.scratchReg
  · exact effect.regs.symm ▸ start.lookupReg
  · exact effect.regs.symm ▸ start.nodeReg
  · exact effect.regs.symm ▸ start.countReg
  · change u.regs.r12 = _
    rw [effect.regs, start.indexReg, BitVec.ofNat_add]
    rfl

end Discv5.CandidateInsert.X86_64
