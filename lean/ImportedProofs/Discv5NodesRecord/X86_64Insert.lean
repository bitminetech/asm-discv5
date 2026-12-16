import Proofs.Discv5NodesRecordX86_64InsertLoad
import ImportedProofs.Discv5NodesRecord.X86_64Increment
import Proofs.Discv5NodesRecordX86_64InsertFrame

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

set_option maxHeartbeats 2800000 in
theorem Buffered.insert (proof : Equal CandidateInsert.X86_64.requirements)
    (resume : Buffered d s u r 88) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s) {idx : Nat} (slot : l.lookupIndex = some idx)
    {auth : CandidateFind.X86_64.Authority} (valid : canonical (childPC s.rip .insert) = true)
    (state : (reader (sendInsert l s.rip u)).word (l.workspace.base+8#64) = l.state)
    (limit : peerCount (reader (sendInsert l s.rip u)) l.lookup ≤ 16)
    (load : InsertLoad l auth s) :
    let c := (sendInsert l s.rip u)
    CandidateInsert.X86_64.Entry auth c ∧
    ∃ t trace, Replay s.rip (continuation s) u (insertTrace l s.rip) c ∧
      CandidateInsert.X86_64.Completed c t trace ∧
      trace.length ≤ 10000 ∧
      Buffered d s t r 92 ∧ DataSame l (reader c) (reader u) ∧
      RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
        active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} := by
  intro c
  have cursor : Cursor s 88 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_insert h.save cursor resume.work resume.lookup resume.buffer resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧ c.regs.rbp = u.regs.rbp ∧
      c.regs.r12 = u.regs.r12 ∧ c.regs.r13 = u.regs.r13 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧ c.regs.rdi = l.workspace.base ∧
      c.regs.rsi = l.lookup ∧ c.regs.rdx = l.view.base := by
    simp only [c,sendInsert,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      NodeAdd.X86_64.platformState,true_and]
    exact ⟨link,trivial⟩
  obtain ⟨sp0,w0,q0,r0,b0,ambient0,scratch,rowAt,bufferAt⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 92) := by
    exact congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 92)) link
  have pcIn : c.rip = childPC s.rip .insert := rfl
  have liveIn : c.ms = none := resume.live
  generalize hc : sendInsert l s.rip u = child at state limit path
  change c = child at hc
  rw [hc] at sp0 w0 q0 r0 b0 ambient0 scratch rowAt bufferAt pushed pcIn liveIn ⊢
  have kept : Retained d s child := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have prior : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  have self : CandidateInsert.X86_64.localId child = l.selfId.base := by
    rw [CandidateInsert.X86_64.localId,CandidateInsert.X86_64.statePtr,CandidateInsert.X86_64.scratch,scratch]
    exact congrArg (fun addr => addr+72#64) state
  have df : child.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node ambient0).trans resume.platform)
  have entry : CandidateInsert.X86_64.Entry auth child :=
    insert_access v h load kept df pcIn (pushed.return_pc sp0) slot sp0 scratch rowAt bufferAt state limit liveIn
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,active,abi,frame,ambient⟩ :=
    insert_run (s := child) proof self rowAt bufferAt entry
  obtain ⟨keep,same,update⟩ := insert_frame v h.target slot kept sp0 rowAt frame
  have data := same.trans prior.row
  have peer := data.peer v resume.peer
  have platform := congrArg NodeAdd.X86_64.platformState ambient
  change NodeAdd.X86_64.platformState t = NodeAdd.X86_64.platformState child at platform
  have pc : t.rip = sitePC s.rip 92 := abi.1.trans (pushed.find_return sp0)
  have restore : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [abi.2.1,sp0,← eq]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨_,req,row,buf,_,work⟩ := abi.2.2.2
  rw [active] at update
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    abi.2.2.1,restore,peer.endpoint,work.trans (w0.trans resume.work),req.trans (q0.trans resume.request),
    row.trans (r0.trans resume.lookup),(platform_of_node (platform.trans ambient0)).trans resume.platform⟩,
    buf.trans (b0.trans resume.buffer),peer⟩,prior,data,update⟩

end Discv5.NodesRecord.X86_64
