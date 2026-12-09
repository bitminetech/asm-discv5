import Proofs.Discv5CandidateInsertX86_64EqualBranch

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

structure FindCall (initial s : Cpu) : Prop where
  cursor : Cursor initial 19 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  left : s.regs.rdi = lookup initial
  right : s.regs.rsi = node initial

def findSetupTrace (s : Cpu) : List Access := [event s.rip 17, event s.rip 18]

theorem findSetup {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : EqualBranched initial s false) :
    ∃ t, Replay initial.rip (continuation initial) s (findSetupTrace initial) t ∧ FindCall initial t := by
  let u := movePC s .rdi s.regs.rbx (sitePC initial.rip 18)
  have p17 := start.cursor.moveAt (j := 18) entry .rdi .rbx 3 rfl (by decide)
  let t := movePC u .rsi u.regs.rbp (sitePC initial.rip 19)
  have p18 := p17.2.moveAt (j := 19) entry .rsi .rbp 3 rfl (by decide)
  refine ⟨t, p17.1.append p18.1, p18.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact start.stackPtr
  · exact start.scratchReg
  · exact start.lookupReg
  · exact start.nodeReg
  · exact start.lookupReg
  · exact start.nodeReg

end Discv5.CandidateInsert.X86_64
