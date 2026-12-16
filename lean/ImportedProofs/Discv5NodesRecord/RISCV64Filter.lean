import ImportedProofs.Discv5NodesRecord.RISCV64Measure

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

theorem Checkpoint.filter_distance (resume : Checkpoint d p base s u r 80)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (before : Unchanged l (reader p u) (reader p s)) {needle : Address}
    (arg : u.regs.get? .x10 = some needle)
    (count : ByteRead p (put u .nextPC (fallPC base 80)) (l.request.base+136#64))
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      ∀ t, Kept u t → t.mem = u.mem → HalfRead p t a)
    (result : DistanceScan l (view p u).byteAt q r needle) :
    ∃ reads, let tr := scanStartTrace base l.request.base ++
        scanTrace base reads (requested q (decodedId r))
      tr.length ≤ 21 ∧
      (∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0) ∧
      ((requested q (decodedId r) = true ∧
        ∃ t, BodyReplay base (link s) u tr t ∧ Checkpoint d p base s t r 88 ∧ t.mem = u.mem ∧ Unchanged l (reader p t) (reader p s)) ∨
       (reference decompressKey verifySignature (inputAt l (reader p s) q) l.descriptor = ignored (inputAt l (reader p s) q) ∧
        ∃ t, BodyReplay base (link s) u (tr ++ exitTrace s base) t ∧
          Restored p s t ∧ t.mem = u.mem ∧ Unchanged l (reader p t) (reader p s))) := by
  have run := Checkpoint.decide_distance resume h loan (inputAt l (reader p s) q) arg count halfwords result
  obtain ⟨reads,steps,addresses,decision⟩ := run
  refine ⟨reads,steps,addresses,?_⟩
  rcases decision with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨ok,t,path,next,mem,
      (unchanged_mem (l := l) (p := p) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) (p := p) mem).trans before⟩

theorem Checkpoint.filter_self (resume : Checkpoint d p base s u r 95)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (before : Unchanged l (reader p u) (reader p s))
    (result : u.regs.get? .x10 = some (if decodedId r = (inputAt l (reader p s) q).table.localId then 1 else 0))
    (endpoint : (endpointOf r).1 ≠ 0) (port : 1024 < (endpointOf r).2.port.toNat)
    (hit : requested q (decodedId r) = true) :
    (Forward (inputAt l (reader p s) q) r ∧
     ∃ t, BodyReplay base (link s) u (selfTrace base) t ∧ Checkpoint d p base s t r 96 ∧ t.mem = u.mem ∧ Unchanged l (reader p t) (reader p s)) ∨
    (reference decompressKey verifySignature (inputAt l (reader p s) q) l.descriptor = ignored (inputAt l (reader p s) q) ∧
     ∃ t, BodyReplay base (link s) u (selfTrace base ++ exitTrace s base) t ∧
       Restored p s t ∧ t.mem = u.mem ∧ Unchanged l (reader p t) (reader p s)) := by
  have run := Checkpoint.decide_self resume h loan (inputAt l (reader p s) q) result
  rcases run with ⟨ok,t,path,next,mem⟩ | ⟨skip,t,path,restored,mem⟩
  · exact .inl ⟨⟨endpoint,port,hit,ok⟩,t,path,next,mem,
      (unchanged_mem (l := l) (p := p) mem).trans before⟩
  · exact .inr ⟨skip,t,path,restored,mem,(unchanged_mem (l := l) (p := p) mem).trans before⟩

end Discv5.NodesRecord.RISCV64
