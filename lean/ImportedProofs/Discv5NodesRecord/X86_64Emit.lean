import Proofs.Discv5NodesRecordX86_64EmitLoad
import ImportedProofs.Discv5NodesRecord.X86_64Search
import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5NodesRecordX86_64EmitFrame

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

theorem Linked.emit_return {t : Cpu} {ret : Address}
    (h : Linked l u t ret) (sp : t.regs.rsp = l.childSP) :
    EmitFound.X86_64.continuation t = ret :=
  h.return_pc sp

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2200000 in
theorem Buffered.emit (proof : Equal EmitFound.X86_64.requirements)
    (action : Equal Action.X86_64.requirements) (copy : Equal Copy.X86_64.requirements)
    (zero : Equal Zero.X86_64.requirements)
    (resume : Buffered d s u r 85) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : EmitFound.X86_64.Grants} (valid : canonical (childPC s.rip .emit) = true)
    (bufferAt : Action.X86_64.buffer (sendEmit l s.rip u) = l.actions.base)
    (capacity : Action.X86_64.capacity (sendEmit l s.rip u) = l.actions.size)
    (ready : QueueReady l (reader s))
    (used : Action.X86_64.used (sendEmit l s.rip u) = usedAt l (reader s))
    (load : EmitLoad l g s) :
    let c := (sendEmit l s.rip u)
    EmitFound.X86_64.Entry g l.actions.size c ∧
    ∃ t trace, Replay s.rip (continuation s) u (emitTrace l s.rip) c ∧
      EmitFound.X86_64.Completed c t trace ∧
      trace.length ≤ 1000 ∧
      Buffered d s t r 87 ∧ InputsSame l (reader t) (reader u) ∧
      Encodes (EmitFound.X86_64.idBytes c) (decodedId r) ∧ EmitFound.X86_64.Result c t r.record := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp resume.ok).2.1
  have small := (OnAddNode.valid_length resume.ok).2
  have cursor : Cursor s 85 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_emit h.save cursor resume.work resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have machine : c.regs.rsp = l.childSP ∧ c.regs.r15 = u.regs.r15 ∧ c.regs.rbp = u.regs.rbp ∧
      c.regs.r12 = u.regs.r12 ∧ c.regs.r13 = u.regs.r13 ∧
      NodeAdd.X86_64.platformState c = NodeAdd.X86_64.platformState u ∧ c.regs.rdi = l.workspace.base := by
    simp only [c,sendEmit,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.set,
      NodeAdd.X86_64.platformState,true_and]
    exact ⟨link,trivial⟩
  obtain ⟨sp0,w0,q0,r0,b0,ambient0,scratch⟩ := machine
  have pushed : Linked l u c (sitePC s.rip 87) := by
    exact congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 87)) link
  have pcIn : c.rip = childPC s.rip .emit := rfl
  have liveIn : c.ms = none := resume.live
  generalize hc : sendEmit l s.rip u = child at bufferAt capacity used path
  change c = child at hc
  rw [hc] at sp0 w0 q0 r0 b0 ambient0 scratch pushed pcIn liveIn ⊢
  have kept : Retained d s child := ⟨fun a out =>
    (pushed.outside v h.target a out.link).trans (resume.retained.cells a out)⟩
  have prior : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  have resident := prior.resident v resume.ok resume.resident
  have df : child.flags.df = s.flags.df :=
    congrArg (fun z => z.2.2.2.2.2) ((platform_of_node ambient0).trans resume.platform)
  have entry : EmitFound.X86_64.Entry g l.actions.size child :=
    emit_access (r := r) v h load kept df pcIn (pushed.emit_return sp0) sp0 scratch
      small encoded resident.raw ready bufferAt capacity used liveIn
  refine ⟨entry,?_⟩
  have cache := (emit_cache (l := l) (s := child) (r := r) scratch small encoded resident.raw).1
  have identity := emit_identity (l := l) (s := child) scratch resident.pub
  obtain ⟨t,trace,done,steps,result,abi,_,_,_,_⟩ :=
    emit_run (r := r) (s := child) proof entry cache
  obtain ⟨keep,same⟩ := EmitX86_64.frame (r := r) (u := child) v h.target sp0
    bufferAt capacity cache result kept
  have data : InputsSame l (reader t) (reader u) := same.before prior
  have peer := data.peer v resume.peer
  have platform := EmitX86_64.platform action copy zero entry done
  have pc : t.rip = sitePC s.rip 87 := abi.2.1.trans (pushed.emit_return sp0)
  have restore : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [abi.2.2.1,sp0,← eq]
    exact BitVec.sub_add_cancel _ _
  have regs := abi.2.2.2
  have work : t.regs.r15 = child.regs.r15 := regs .r15 (by simp)
  have req : t.regs.rbp = child.regs.rbp := regs .rbp (by simp)
  have row : t.regs.r12 = child.regs.r12 := regs .r12 (by simp)
  have buf : t.regs.r13 = child.regs.r13 := regs .r13 (by simp)
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    abi.1,restore,peer.endpoint,work.trans (w0.trans resume.work),req.trans (q0.trans resume.request),
    row.trans (r0.trans resume.lookup),(platform_of_node (platform.trans ambient0)).trans resume.platform⟩,
    buf.trans (b0.trans resume.buffer),peer⟩,data,identity,result⟩

end Discv5.NodesRecord.X86_64
