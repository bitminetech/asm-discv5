import Proofs.Discv5NodesRecordARM64SelfLoad
import Proofs.Discv5NodesRecordARM64DistanceLoad
import ImportedProofs.Discv5NodesRecord.ARM64Decide
import Equal.Discv5LogDistanceARM64
import Equal.Discv5ByteEqualARM64
import ImportedProofs.Discv5NodesRecord.ARM64Stable

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

open Discv5.Bucket.ARM64 (stack)

variable {q : Request}

theorem unchanged_mem {t : State} (mem : t.mem = u.mem) : Unchanged l (reader t) (reader u) := by
  intro a _
  change t.mem.read8 a = u.mem.read8 a
  rw [mem]

theorem Checkpoint.measure (resume : Checkpoint d s u r 61)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (load : DistanceLoad l s) :
    let c := sendDistance l s.pc u
    LogDistance.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (distanceTrace s.pc) c ∧
      LogDistance.ARM64.Completed c t trace ∧ trace.length ≤ 40 ∧
      Checkpoint d s t r 65 ∧ t.mem = c.mem ∧ Unchanged l (reader t) (reader s) ∧
      DistanceScan l t.mem.read8 q r (t.readReg64 .x0) := by
  have latest : Unchanged l (reader (sendDistance l s.pc u)) (reader s) := before
  obtain ⟨responder,request,_,_⟩ := request_inputs v init latest
  have run := Checkpoint.distance ARM64.discv5_log_distance.equal resume v h loan
    responder request load
  generalize sendDistance l s.pc u = child at run latest ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,mem,
    (unchanged_mem (l := l) mem).trans latest,result⟩

theorem Checkpoint.compare_self (resume : Checkpoint d s u r 73)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (grant : u.mem.canRead (l.workspace.base+8#64) 8 = true)
    (init : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (load : SelfLoad l s) :
    let c := sendEqual l s.pc u
    Requirements.ByteEqual.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (equalTrace l s.pc) c ∧
      Requirements.ByteEqual.ARM64.Completed c t trace ∧ trace.length = 229 ∧
      Checkpoint d s t r 79 ∧ t.mem = c.mem ∧ Unchanged l (reader t) (reader s) ∧
      t.readReg64 .x0 = (if decodedId r = (inputAt l (reader s) q).table.localId then 1 else 0) := by
  have latest : Unchanged l (reader (sendEqual l s.pc u)) (reader s) := before
  obtain ⟨_,_,_,localId⟩ := request_inputs v init latest
  have state := (before.routing.table v init).1
  have run := Checkpoint.equal ARM64.discv5_equal.equal resume v h loan
    grant state localId load
  generalize sendEqual l s.pc u = child at run latest ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,mem,
    (unchanged_mem (l := l) mem).trans latest,result⟩

end Discv5.NodesRecord.ARM64
