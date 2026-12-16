import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64InsertAccess

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateInsert.X86_64

structure InsertMap (l : Layout) (authority : CandidateFind.X86_64.Authority) (s : Cpu) (ret : Discv5.Baseline.Address) : Prop where
  callerImage : CandidateInsert.X86_64.ImageLoaded s.rip s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalPC s.rip) s.mem
  findImage : Discv5.CandidateFind.X86_64.ImageLoaded (findPC s.rip) s.mem
  closerImage : Discv5.Model.Closer.X86_64.ImageLoaded (closerPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeBelow : 11264 ≤ s.rip.toNat
  codeValid : ∀ r ∈ code s.rip, r.Valid
  safe : ∀ r ∈ code s.rip, r.Disjoint l.childStack ∧ r.Disjoint l.stateRegion
  executable : ∀ r ∈ code s.rip, Executable authority.toAuthority r
  read : Readable authority.toAuthority l.stack
  workRead : Readable authority.toAuthority l.workspace
  stateRead : Readable authority.toAuthority l.stateRegion
  write : ∀ a, l.childStack.Contains a ∨ l.candidates.Contains a → authority.write a
  canon : canonical ret = true
  exec : authority.exec ret
  outside : (∀ r ∈ code s.rip, ¬r.Contains ret) ∧
      ¬l.childStack.Contains ret ∧ ¬l.stateRegion.Contains ret

/-- Static placement and platform permissions, independent of mutable data. -/
structure InsertLoad (l : Layout) (authority : CandidateFind.X86_64.Authority) (initial : Cpu) : Prop where
  clear : initial.flags.df = false
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .insert →
    Outer l initial s →
    InsertMap l authority s (sitePC initial.rip 92)

theorem insert_access {l : Layout} {d : Descriptor l} {authority : CandidateFind.X86_64.Authority}
    {initial s : Cpu} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l initial) (load : InsertLoad l authority initial)
    (keep : Retained d initial s)
    (df : s.flags.df = initial.flags.df)
    (pc : s.rip = NodesRecord.X86_64.childPC initial.rip .insert) (ra : continuation s = sitePC initial.rip 92)
    (slot : l.lookupIndex = some idx)
    (sp : s.regs.rsp = l.childSP)
    (work : scratch s = l.workspace.base)
    (row : lookup s = l.lookup)
    (buf : node s = l.view.base)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader s) l.lookup ≤ 16)
    (running : s.ms = none) :
    CandidateInsert.X86_64.Entry authority s := by
  have image := load.mapped s pc (keep.external v h)
  have back := ra
  exact insert_entry v h.target slot sp work row buf
    ptr bound running
    (df.trans load.clear) image.callerImage image.equalImage
    image.findImage image.closerImage image.copyImage
    image.codeBelow image.codeValid image.safe
    image.executable image.read image.workRead
    image.stateRead image.write (by rw [back]; exact image.canon)
    (by rw [back]; exact image.exec) (by rw [back]; exact image.outside)

end Discv5.NodesRecord.X86_64
