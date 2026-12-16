import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64FindAccess

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateFind.X86_64

structure FindMap (l : Layout) (auth : CandidateFind.X86_64.Authority) (s : Cpu) (ret : Discv5.Baseline.Address) : Prop where
  caller : CandidateFind.X86_64.ImageLoaded s.rip s.mem
  callee : Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem
  valid : (CandidateFind.X86_64.callerCode s).Valid
  child : (calleeCode s).Valid
  below : 11072 ≤ s.rip.toNat
  apart : (calleeCode s).Disjoint (CandidateFind.X86_64.callerCode s)
  code : (CandidateFind.X86_64.callerCode s).Disjoint l.childStack
  other : (calleeCode s).Disjoint l.childStack
  callerExec : Executable auth.toAuthority (CandidateFind.X86_64.callerCode s)
  calleeExec : Executable auth.toAuthority (calleeCode s)
  scratch : Readable auth.toAuthority l.workspace
  state : Readable auth.toAuthority l.stateRegion
  read : Readable auth.toAuthority l.stack
  write : ∀ a, l.childStack.Contains a → auth.write a
  canon : canonical ret = true
  exec : auth.exec ret
  separateReturn : ¬(CandidateFind.X86_64.callerCode s).Contains ret ∧
      ¬(calleeCode s).Contains ret

/-- Static placement and platform permissions, independent of mutable data. -/
structure FindLoad (l : Layout) (auth : CandidateFind.X86_64.Authority) (initial : Cpu) : Prop where
  clear : initial.flags.df = false
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .find →
    Outer l initial s →
    FindMap l auth s (sitePC initial.rip 83)

theorem find_access {l : Layout} {d : Descriptor l} {auth : CandidateFind.X86_64.Authority}
    {initial s : Cpu} {request : Request} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l initial) (load : FindLoad l auth initial)
    (keep : Retained d initial s)
    (df : s.flags.df = initial.flags.df)
    (pc : s.rip = NodesRecord.X86_64.childPC initial.rip .find) (ra : continuation s = sitePC initial.rip 83)
    (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader initial) request)
    (before : Unchanged l (reader s) (reader initial))
    (running : s.ms = none)
    (sp : s.regs.rsp = l.childSP)
    (row : lookup s = l.lookup)
    (query : needle s = l.view.base) :
    CandidateFind.X86_64.Entry auth s := by
  have image := load.mapped s pc (keep.external v h)
  have back := ra
  exact find_entry v h.target slot prior before running sp
    row query image.caller
    image.callee image.valid image.child
    image.below image.apart image.code
    image.other (df.trans load.clear) image.callerExec
    image.calleeExec image.scratch image.state
    image.read image.write (by rw [back]; exact image.canon)
    (by rw [back]; exact image.exec) (by rw [back]; exact image.separateReturn)

end Discv5.NodesRecord.X86_64
