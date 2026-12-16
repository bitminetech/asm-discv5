import ImportedProofs.Discv5NodesRecord.ARM64Self
import ImportedProofs.Discv5NodesRecord.ARM64Distance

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

theorem Checkpoint.decide_distance (v : l.Valid) (resume : Checkpoint d s u r 65)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (i : Input)
    (count : u.mem.canRead (l.request.base+136#64) 1 = true)
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      u.mem.canRead a 2 = true)
    (result : DistanceScan l u.mem.read8 i.request r (u.readReg64 .x0)) :
    ∃ reads, let tr := scanStartTrace s.pc l.request.base ++
        scanTrace s.pc reads (requested i.request (decodedId r))
      tr.length ≤ 21 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested i.request (decodedId r) = true ∧
        ∃ t, Replay s.pc (continuation s) u tr t ∧ Checkpoint d s t r 73 ∧ t.mem = u.mem) ∨
       (reference decompressKey verifySignature i l.descriptor = ignored i ∧
        ∃ t, Replay s.pc (continuation s) u (tr ++ finishTrace s) t ∧
          Restored s t ∧ t.mem = u.mem)) := by
  obtain ⟨reads,t,run,steps,next,mem,access⟩ := resume.scan h loan count halfwords result
  refine ⟨reads,steps,access,?_⟩
  cases hit : requested i.request (decodedId r) with
  | true =>
    rw [hit] at next run
    exact .inl ⟨rfl,t,run,next,mem⟩
  | false =>
    rw [hit] at next run
    obtain ⟨z,tail,done,same⟩ := Checkpoint.leave next v h loan
    exact .inr ⟨Descriptor.bypassed (d := d) resume.ok (.distance hit),
      z,run.append tail,done,same.trans mem⟩

theorem Checkpoint.decide_self (v : l.Valid) (resume : Checkpoint d s u r 79)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (i : Input)
    (result : u.readReg64 .x0 = (if decodedId r = i.table.localId then 1 else 0)) :
    (decodedId r ≠ i.table.localId ∧
     ∃ t, Replay s.pc (continuation s) u (selfTrace s.pc) t ∧ Checkpoint d s t r 80 ∧ t.mem = u.mem) ∨
    (reference decompressKey verifySignature i l.descriptor = ignored i ∧
     ∃ t, Replay s.pc (continuation s) u (selfTrace s.pc ++ finishTrace s) t ∧
       Restored s t ∧ t.mem = u.mem) := by
  have cursor : Cursor s 79 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := self_branch h.save cursor
  let t := selfStatus s.pc u
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.after_scan fixed pc
  rw [result] at next
  by_cases same : decodedId r = i.table.localId
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 112 := by
      rw [if_pos same]
      decide
    rw [target] at next
    obtain ⟨z,tail,done,mem⟩ := next.leave v h loan
    exact .inr ⟨Descriptor.bypassed (d := d) resume.ok (.self same),z,run.append tail,done,mem⟩
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 80 := by
      rw [if_neg same]
      rfl
    rw [target] at next
    exact .inl ⟨same,t,run,next,rfl⟩

end Discv5.NodesRecord.ARM64
