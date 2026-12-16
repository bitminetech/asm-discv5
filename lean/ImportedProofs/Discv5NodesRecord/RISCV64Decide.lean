import ImportedProofs.Discv5NodesRecord.RISCV64Self
import ImportedProofs.Discv5NodesRecord.RISCV64Distance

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

theorem Checkpoint.decide_distance (resume : Checkpoint d p base s u r 80)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (i : Input) {needle : Address}
    (arg : u.regs.get? .x10 = some needle)
    (count : ByteRead p (put u .nextPC (fallPC base 80)) (l.request.base+136#64))
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      ∀ t, Kept u t → t.mem = u.mem → HalfRead p t a)
    (result : DistanceScan l (view p u).byteAt i.request r needle) :
    ∃ reads, let tr := scanStartTrace base l.request.base ++
        scanTrace base reads (requested i.request (decodedId r))
      tr.length ≤ 21 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested i.request (decodedId r) = true ∧
        ∃ t, BodyReplay base (link s) u tr t ∧ Checkpoint d p base s t r 88 ∧ t.mem = u.mem) ∨
       (reference decompressKey verifySignature i l.descriptor = ignored i ∧
        ∃ t, BodyReplay base (link s) u (tr ++ exitTrace s base) t ∧
          Restored p s t ∧ t.mem = u.mem)) := by
  obtain ⟨reads,t,run,steps,next,mem,access⟩ := resume.scan h loan arg count halfwords result
  refine ⟨reads,steps,access,?_⟩
  cases hit : requested i.request (decodedId r) with
  | true =>
    rw [hit] at next run
    exact .inl ⟨rfl,t,run,next,mem⟩
  | false =>
    rw [hit] at next run
    obtain ⟨z,tail,done,same⟩ := Checkpoint.leave next h loan
    exact .inr ⟨Descriptor.bypassed (d := d) resume.ok (.distance hit),
      z,run.append tail,done,same.trans mem⟩

theorem Checkpoint.decide_self (resume : Checkpoint d p base s u r 95)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (i : Input)
    (result : u.regs.get? .x10 = some (if decodedId r = i.table.localId then 1 else 0)) :
    (decodedId r ≠ i.table.localId ∧
     ∃ t, BodyReplay base (link s) u (selfTrace base) t ∧ Checkpoint d p base s t r 96 ∧ t.mem = u.mem) ∨
    (reference decompressKey verifySignature i l.descriptor = ignored i ∧
     ∃ t, BodyReplay base (link s) u (selfTrace base ++ exitTrace s base) t ∧
       Restored p s t ∧ t.mem = u.mem) := by
  obtain ⟨run,kept,pc⟩ := self_branch (resume.ready h loan) resume.pc result
  let t := selfStatus base (if decodedId r = i.table.localId then 1 else 0) u
  have fixed : scanFrame t = scanFrame u := by
    unfold scanFrame spare t selfStatus branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have next := resume.after_scan fixed pc kept rfl
  by_cases same : decodedId r = i.table.localId
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 133 := by
      rw [if_pos same]
      decide
    rw [target] at next
    obtain ⟨z,tail,done,mem⟩ := next.leave h loan
    exact .inr ⟨Descriptor.bypassed (d := d) resume.ok (.self same),z,run.append tail,done,mem⟩
  · have target : selfTarget (if decodedId r = i.table.localId then 1 else 0) = 96 := by
      rw [if_neg same]
      rfl
    rw [target] at next
    exact .inl ⟨same,t,run,next,rfl⟩

end Discv5.NodesRecord.RISCV64
