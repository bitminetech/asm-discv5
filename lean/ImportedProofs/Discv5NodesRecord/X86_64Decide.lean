import ImportedProofs.Discv5NodesRecord.X86_64Self
import ImportedProofs.Discv5NodesRecord.X86_64Distance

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

theorem Checkpoint.decide_distance (v : l.Valid) (resume : Checkpoint d s u r 52)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (i : Input)
    (exit : canonical (sitePC s.rip 96) = true)
    (hitPC : canonical (sitePC s.rip 62) = true) (back : canonical (sitePC s.rip 54) = true)
    (result : DistanceScan l u.mem.read i.request r u.regs.rax) :
    ∃ reads, let tr := scanStartTrace s.rip l.request.base ++
        scanTrace s.rip reads (requested i.request (decodedId r))
      tr.length ≤ 28 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested i.request (decodedId r) = true ∧
        ∃ t, Replay s.rip (continuation s) u tr t ∧ Checkpoint d s t r 62 ∧ t.mem = u.mem) ∨
       (reference decompressKey verifySignature i l.descriptor = ignored i ∧
        ∃ t, Replay s.rip (continuation s) u (tr ++ finishTrace s) t ∧
          Restored s t ∧ t.mem = u.mem)) := by
  obtain ⟨reads,t,run,steps,next,mem,access⟩ := resume.scan h loan exit hitPC back result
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

theorem Checkpoint.decide_self (v : l.Valid) (resume : Checkpoint d s u r 67)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (i : Input) (exit : canonical (sitePC s.rip 96) = true)
    (result : u.regs.rax = (if decodedId r = i.table.localId then 1 else 0)) :
    (decodedId r ≠ i.table.localId ∧
     ∃ t, Replay s.rip (continuation s) u (selfTrace s.rip) t ∧ Checkpoint d s t r 69 ∧ t.mem = u.mem) ∨
    (reference decompressKey verifySignature i l.descriptor = ignored i ∧
     ∃ t, Replay s.rip (continuation s) u (selfTrace s.rip ++ finishTrace s) t ∧
       Restored s t ∧ t.mem = u.mem) := by
  have cursor : Cursor s 67 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨run,pc⟩ := self_branch h.save cursor exit
  let t := selfStatus s.rip u
  have fixed : scanFrame t = scanFrame u := rfl
  have next := resume.after_scan fixed pc
  rw [result] at next
  by_cases same : decodedId r = i.table.localId
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 96 := by
      rw [if_pos same]
      decide
    rw [target] at next
    obtain ⟨z,tail,done,mem⟩ := next.leave v h loan
    exact .inr ⟨Descriptor.bypassed (d := d) resume.ok (.self same),z,run.append tail,done,mem⟩
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 69 := by
      rw [if_neg same]
      rfl
    rw [target] at next
    exact .inl ⟨same,t,run,next,rfl⟩

end Discv5.NodesRecord.X86_64
