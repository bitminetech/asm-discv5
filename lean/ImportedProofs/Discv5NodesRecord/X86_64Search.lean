import Proofs.Discv5NodesRecordX86_64FindLoad
import ImportedProofs.Discv5NodesRecord.X86_64Buffered
import Proofs.Discv5NodesRecordX86_64FindFrame

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

theorem Linked.find_return {t : Cpu} {ret : Address}
    (h : Linked l u t ret) (sp : t.regs.rsp = l.childSP) :
    CandidateFind.X86_64.continuation t = ret :=
  h.return_pc sp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3600000 in
theorem Buffered.search (proof : Equal CandidateFind.X86_64.requirements)
    (resume : Buffered d s u r 80) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    {auth : CandidateFind.X86_64.Authority} (valid : canonical (childPC s.rip .find) = true)
    (limit : peerCount (reader u) l.lookup ≤ 16)
    {q : Request} (init : Initial l (reader s) q) (original : Unchanged l (reader u) (reader s))
    (load : FindLoad l auth s) :
    let c := sendFind l s.rip u
    CandidateFind.X86_64.Entry auth c ∧
    ∃ t trace, Replay s.rip (continuation s) u (findTrace l s.rip) c ∧
      CandidateFind.X86_64.Completed c t trace ∧
      trace.length ≤ CandidateFind.X86_64.bound ∧
      Buffered d s t r 83 ∧ DataSame l (reader t) (reader u) ∧
      ∃ word : Address, t.regs.rax = word ∧ (word ≠ 0 ↔ seenAt l (reader u) = true) := by
  intro c
  have cursor : Cursor s 80 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_find h.save cursor resume.lookup resume.buffer resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧
      c.regs.rbp = u.regs.rbp ∧ c.regs.r12 = u.regs.r12 ∧ c.regs.r13 = u.regs.r13 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧
      CandidateFind.X86_64.lookup c = l.lookup ∧ CandidateFind.X86_64.needle c = l.view.base := by
    simp only [c,sendFind,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      NodeAdd.X86_64.platformState,CandidateFind.X86_64.lookup,CandidateFind.X86_64.needle,true_and]
    exact ⟨link,trivial⟩
  obtain ⟨sp0,w0,q0,r0,b0,ambient0,left,right⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 83) := by
    exact congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 83)) link
  have pcIn : c.rip = childPC s.rip .find := rfl
  have liveIn : c.ms = none := resume.live
  generalize hc : sendFind l s.rip u = child at path
  change c = child at hc
  rw [hc] at sp0 w0 q0 r0 b0 ambient0 left right pushed pcIn liveIn ⊢
  have saved : Retained d s child := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have prior : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  have df : child.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node ambient0).trans resume.platform)
  have entry : CandidateFind.X86_64.Entry auth child :=
    find_access v h load saved df pcIn (pushed.find_return sp0) slot init
      ((prior.unchanged v).trans original) liveIn sp0 left right
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,abi,result,frame,ambient⟩ :=
    find_run (s := child) proof v slot left right entry
  obtain ⟨keep,same,platform⟩ := find_frame v h.target sp0 saved frame ambient
  have data := same.trans prior
  have peer := data.peer v resume.peer
  have pc : t.rip = sitePC s.rip 83 := done.2.trans (pushed.find_return sp0)
  have restore : t.regs.rsp = l.saved.base := by
    rw [abi.2.1,sp0,← link,BitVec.sub_add_cancel,resume.sp]
  obtain ⟨_,req,row,buf,_,work⟩ := abi.2.2.2
  have found : t.regs.rax ≠ 0 ↔ seenAt l (reader child) = true := result
  rw [prior.seen v slot limit] at found
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    abi.2.2.1,restore,peer.endpoint,work.trans (w0.trans resume.work),req.trans (q0.trans resume.request),
    row.trans (r0.trans resume.lookup),
    (platform_of_node (platform.trans ambient0)).trans resume.platform⟩,buf.trans (b0.trans resume.buffer),peer⟩,
    data,_,rfl,found⟩

end Discv5.NodesRecord.X86_64
