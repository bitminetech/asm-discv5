import Proofs.Discv5NodesRecordX86_64SelfLoad
import Proofs.Discv5NodesRecordX86_64DistanceLoad
import ImportedProofs.Discv5NodesRecord.X86_64Decide
import Equal.Discv5LogDistanceX86_64
import Equal.Discv5ByteEqualX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Stable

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



variable {q : Request}

theorem unchanged_mem {t : Cpu} (mem : t.mem = u.mem) : Unchanged l (reader t) (reader u) := by
  intro a _
  change t.mem.read a = u.mem.read a
  rw [mem]

theorem Checkpoint.measure (resume : Checkpoint d s u r 49)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : LogDistance.X86_64.Authority}
    (valid : canonical (childPC s.rip .distance) = true)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (load : DistanceLoad l g s) :
    let c := sendDistance l s.rip u
    LogDistance.X86_64.Entry g c ∧
    ∃ t trace, Replay s.rip (continuation s) u (distanceTrace l s.rip) c ∧
      LogDistance.X86_64.Completed c t trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s t r 52 ∧ t.mem = c.mem ∧ Unchanged l (reader t) (reader s) ∧
      DistanceScan l t.mem.read q r t.regs.rax := by
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have pushed : Linked l u (sendDistance l s.rip u) (sitePC s.rip 52) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 52)) link
  have same : DataSame l (reader (sendDistance l s.rip u)) (reader u) := by
    generalize sendDistance l s.rip u = child at pushed ⊢
    exact fun a hit => pushed.outside v h.target a (hit.link v)
  have latest := (same.unchanged v).trans before
  obtain ⟨responder,request,_,_⟩ := request_inputs v init latest
  have run := Checkpoint.distance X86_64.discv5_log_distance.equal resume v h loan
    valid responder request load
  generalize sendDistance l s.rip u = child at run latest ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,mem,
    (unchanged_mem (l := l) mem).trans latest,result⟩

theorem Checkpoint.compare_self (resume : Checkpoint d s u r 62)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {g : Requirements.ByteEqual.X86_64.Authority}
    (valid : canonical (childPC s.rip .equal) = true)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (load : SelfLoad l g s) :
    let c := sendEqual l s.rip u
    Requirements.ByteEqual.X86_64.Entry g c ∧
    ∃ t trace, Replay s.rip (continuation s) u (equalTrace l s.rip) c ∧
      Requirements.ByteEqual.X86_64.Completed c t trace ∧ trace.length = 295 ∧
      Checkpoint d s t r 67 ∧ t.mem = c.mem ∧ Unchanged l (reader t) (reader s) ∧
      t.regs.rax = (if decodedId r = (inputAt l (reader s) q).table.localId then 1 else 0) := by
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have pushed : Linked l u (sendEqual l s.rip u) (sitePC s.rip 67) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 67)) link
  have same : DataSame l (reader (sendEqual l s.rip u)) (reader u) := by
    generalize sendEqual l s.rip u = child at pushed ⊢
    exact fun a hit => pushed.outside v h.target a (hit.link v)
  have latest := (same.unchanged v).trans before
  obtain ⟨_,_,_,localId⟩ := request_inputs v init latest
  have state := (before.routing.table v init).1
  have run := Checkpoint.equal X86_64.discv5_equal.equal resume v h loan
    state valid localId load
  generalize sendEqual l s.rip u = child at run latest ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,mem,
    (unchanged_mem (l := l) mem).trans latest,result⟩

end Discv5.NodesRecord.X86_64
