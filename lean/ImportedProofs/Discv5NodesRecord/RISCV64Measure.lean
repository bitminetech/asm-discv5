import Proofs.Discv5NodesRecordRISCV64SelfLoad
import Proofs.Discv5NodesRecordRISCV64DistanceLoad
import ImportedProofs.Discv5NodesRecord.RISCV64Decide
import Equal.Discv5LogDistanceRISCV64
import Equal.Discv5ByteEqualRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Stable

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.Bucket.RISCV64 (stack)

variable {q : Request}

theorem unchanged_mem {t : Machine} (mem : t.mem = u.mem) : Unchanged l (reader p t) (reader p u) := by
  intro a _
  change (t.mem[(p.physical a).toNat]?).getD 0 = (u.mem[(p.physical a).toNat]?).getD 0
  rw [mem]

theorem Checkpoint.measure (resume : Checkpoint d p base s u r 75)
    (v : l.Valid) (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (aligned : Sail.BitVec.access (childPC base .distance) 0 = 0#1)
    (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s))
    (load : DistanceLoad l p s base) :
    let c := sendDistance l base u
    LogDistance.RISCV64.Entry (view p c) c (childPC base .distance) ∧
    ∃ t trace word, BodyReplay base (link s) u (distanceTrace base) c ∧
      LogDistance.RISCV64.Completed (childPC base .distance) c t trace ∧ trace.length ≤ 315 ∧
      Checkpoint d p base s t r 80 ∧ t.mem = c.mem ∧ Unchanged l (reader p t) (reader p s) ∧
      t.regs.get? .x10 = some word ∧ DistanceScan l (view p t).byteAt q r word := by
  have latest : Unchanged l (reader p (sendDistance l base u)) (reader p s) := before
  obtain ⟨responder,request,_,_⟩ := request_inputs v init latest
  have run := Checkpoint.distance RISCV64.discv5_log_distance.equal resume v h loan
    aligned responder request load
  generalize sendDistance l base u = child at run latest ⊢
  obtain ⟨entry,t,trace,word,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,word,path,done,bound,next,mem,
    (unchanged_mem (l := l) (p := p) mem).trans latest,result⟩

theorem Checkpoint.compare_self (resume : Checkpoint d p base s u r 88)
    (v : l.Valid) (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (grant : WordRead p (put u .nextPC (fallPC base 88)) (l.workspace.base+8#64))
    (aligned : Sail.BitVec.access (childPC base .equal) 0 = 0#1)
    (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s))
    (load : SelfLoad l p s base) :
    let c := sendEqual l base u
    Requirements.ByteEqual.RISCV64.Entry (view p c) c ∧
    ∃ t trace, BodyReplay base (link s) u (equalTrace l base) c ∧
      Requirements.ByteEqual.RISCV64.Completed c t trace ∧ trace.length = 292 ∧
      Checkpoint d p base s t r 95 ∧ t.mem = c.mem ∧ Unchanged l (reader p t) (reader p s) ∧
      t.regs.get? .x10 = some (if decodedId r = (inputAt l (reader p s) q).table.localId then 1 else 0) := by
  have latest : Unchanged l (reader p (sendEqual l base u)) (reader p s) := before
  obtain ⟨_,_,_,localId⟩ := request_inputs v init latest
  have state := (before.routing.table v init).1
  have run := Checkpoint.equal RISCV64.discv5_equal.equal resume v h loan
    grant state aligned localId load
  generalize sendEqual l base u = child at run latest ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,mem,result⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,mem,
    (unchanged_mem (l := l) (p := p) mem).trans latest,result⟩

end Discv5.NodesRecord.RISCV64
