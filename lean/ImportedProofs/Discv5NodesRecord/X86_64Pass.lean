import Proofs.Discv5NodesRecordFixed
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Reject
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 420000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

structure EndpointSite {l : Layout} (desc : Descriptor l) (s t : Cpu)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  raw : RecordAt (recordView l t.mem.read) desc.wire
  pub : Published (atBase t.mem l.output.base) r
  retained : Retained desc s t
  pc : t.rip = childPC s.rip .endpoint
  ret : continuation t = sitePC s.rip 45
  live : t.ms = none
  sp : t.regs.rsp = l.childSP
  src : t.regs.rdi = l.output.base
  dst : t.regs.rsi = l.endpointBuffer.base
  work : t.regs.r15 = l.workspace.base
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

open Discv5.OnAddNode.X86_64 (reader)

private theorem endpoint_push {r : ENRDecode.CheckedRecord} {t : Cpu}
    (v : l.Valid) (h : HeaderEntry l s) (resume : DecodeResume d s u)
    (ok : OnAddNode.accepted d.wire = some r)
    (pub : Published (atBase u.mem l.output.base) r)
    (mem : t.mem = u.mem.writeSize .q l.childSP (sitePC s.rip 45))
    (sp : t.regs.rsp = l.childSP) :
    continuation t = sitePC s.rip 45 ∧ RecordAt (recordView l t.mem.read) d.wire ∧
    Published (atBase t.mem l.output.base) r ∧ Retained d s t ∧ DataSame l (reader t) (reader u) := by
  have keep := resume.retained v
  have ret : continuation t = sitePC s.rip 45 := by
    change t.mem.readSize .q t.regs.rsp = _
    rw [mem,sp,read_write_word]
  have away (a : Address) (out : ¬l.link.Contains a) : t.mem.read a = u.mem.read a := by
    rw [mem]
    apply writeN_outside
    intro i hi eq
    apply out
    rw [eq]
    exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,h.target]; exact hi)
  have raw := record_preserved (n := t.mem.read) resume.bytes v (OnAddNode.valid_length ok).2
    (fun a hit => away a (Layout.record_link v a hit))
  refine ⟨ret,raw,?_,⟨fun a out => (away a out.link).trans (keep.cells a out)⟩,
    fun a hit => away a (hit.link v)⟩
  apply Published.preserve pub (accepted_key ok)
  intro i hi
  have inside : l.output.Contains (l.output.base + BitVec.ofNat 64 i) :=
    offset_in (Layout.output_inside v).1 (by change i < 3208; omega)
  exact away _ (fun hit => v.workspaceStack _ ((Layout.output_inside v).2 _ inside)
    ((Layout.stack_partition v).2.1.2 _ hit))

theorem DecodeResume.pass (resume : DecodeResume d s u) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (canonicalExit : canonical (sitePC s.rip 96) = true)
    (valid : canonical (childPC s.rip .endpoint) = true)
    (zero : u.regs.rax = 0#64) :
    ∃ t r, Replay s.rip (continuation s) u (selectTrace s.rip ++ endpointTrace l s.rip) t ∧
      DataSame l (reader t) (reader u) ∧ EndpointSite d s t r := by
  have keep := resume.retained v
  let a := selectedStatus s.rip u
  let t := sendEndpoint l s.rip a
  obtain ⟨r,ok,pub⟩ := resume.result.admit zero
  have cursor : Cursor s 40 u := ⟨resume.pc,resume.live,keep.image h loan⟩
  obtain ⟨path,next⟩ := select_run h.save cursor canonicalExit
  have atSite : statusTarget u.regs.rax = 42 := if_pos zero
  rw [atSite] at next
  have call := send_endpoint h.save next resume.work resume.sp h.target valid
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have mem : t.mem = u.mem.writeSize .q l.childSP (sitePC s.rip 45) := by rw [← link]; rfl
  obtain ⟨ret,raw,published,frame,same⟩ := endpoint_push (t := t) v h resume ok pub mem link
  have regs : t.ms = u.ms ∧ t.regs.r15 = u.regs.r15 ∧ t.regs.rbp = u.regs.rbp ∧
      t.regs.r12 = u.regs.r12 ∧ t.regs.rdi = l.output.base ∧
      t.regs.rsi = l.endpointBuffer.base ∧ t.rip = childPC s.rip .endpoint ∧
      Crypto.X86_64.platformState t = Crypto.X86_64.platformState u := by
    simp only [t,sendEndpoint,Cpu.setRip,Cpu.push,Cpu.setReg,Cpu.writeMem,a,Regs.set,
      Crypto.X86_64.platformState,selectedStatus,ChallengeFind.X86_64.testRax,
      Layout.endpoint_base,Flags.logic,Flags.fromResult,and_self]
  obtain ⟨machine,work,req,row,src,dst,pc,platform⟩ := regs
  exact ⟨t,r,path.append call,same,ok,raw,published,frame,pc,ret,machine.trans resume.live,link,src,dst,
    work.trans resume.work,req.trans resume.request,row.trans resume.lookup,
    platform.trans resume.platform⟩

end Discv5.NodesRecord.X86_64
