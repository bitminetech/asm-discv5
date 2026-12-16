import ImportedProofs.Discv5NodesRecord.ARM64PortTrace

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : State} {g : AdmitLoad l s} {h : AdmitLoad l t}

open Discv5.LogDistance.ARM64 (readNodeId idWord)

private theorem same_id {m n : Memory} {ptr : Address}
    (same : readNodeId m ptr = readNodeId n ptr) (i : Nat) (hi : i < 4) :
    idWord m ptr i = idWord n ptr i := by
  have word (src : Memory) :
      (readNodeId src ptr).extractLsb' (64 * (3 - i)) 64 = idWord src ptr i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      unfold readNodeId <;>
      repeat' first
        | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
        | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
        | rw [BitVec.extractLsb'_eq_self]
  rw [← word,← word n,same]

theorem DistanceVisit.trace {ta tb : List LogDistance.ARM64.Access} {xs ys : List Address}
    (valid : l.Valid) (initial : Initial l (reader s) q) (other : Initial l (reader t) q) (pc : s.pc = t.pc)
    (a : DistanceVisit d r q g u y ta xs) (b : DistanceVisit d r q h v z tb ys) : ta = tb := by
  obtain ⟨ea,ua,_,da,_,ca,ma,fa,_⟩ := a
  obtain ⟨eb,ub,_,db,_,cb,mb,fb,_⟩ := b
  have responder := (request_inputs valid initial fa).1.trans (request_inputs valid other fb).1.symm
  have nodeA : readNodeId ua.mem l.output.base = decodedId r :=
    ca.resident.pub.node_id (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)
  have nodeB : readNodeId ub.mem l.output.base = decodedId r :=
    cb.resident.pub.node_id (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)
  have node := nodeA.trans nodeB.symm
  rw [ma,mb] at responder node
  have abi := ARM64.discv5_log_distance.equal.abi
  have pair := ARM64.discv5_log_distance.equal.publicTrace
  simp only [LogDistance.ARM64.requirements] at abi pair
  have stackA := (abi _ _ _ ea da).2.1
  have stackB := (abi _ _ _ eb db).2.1
  have sp := ca.sp.trans cb.sp.symm
  rw [stackA,stackB] at sp
  apply pair _ _ _ _ _ _ ea eb _ da db
  refine ⟨?_,rfl,rfl,sp,?_,?_⟩
  · rw [pc]; rfl
  · rw [← da.2.1,← db.2.1,ca.pc,cb.pc,pc]
  · intro i hi
    exact ⟨same_id responder i hi,same_id node i hi⟩

end Discv5.NodesRecord.ARM64
