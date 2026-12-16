import ImportedProofs.Discv5NodesRecord.X86_64PortTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Cpu} {g : AdmitLoad l s} {h : AdmitLoad l t}

open Discv5.LogDistance.X86_64 (readNodeId idWord)

private theorem same_id {m n : Mem} {ptr : Address}
    (same : readNodeId m ptr = readNodeId n ptr) (i : Nat) (hi : i < 4) :
    idWord m ptr i = idWord n ptr i := by
  have word (src : Mem) :
      (readNodeId src ptr).extractLsb' (64 * (3 - i)) 64 = idWord src ptr i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      unfold readNodeId <;>
      repeat' first
        | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
        | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
        | rw [BitVec.extractLsb'_eq_self]
  rw [← word,← word n,same]

theorem DistanceVisit.trace {ta tb : List LogDistance.X86_64.Access} {xs ys : List Address}
    (valid : l.Valid) (initial : Initial l (reader s) q) (other : Initial l (reader t) q) (pc : s.rip = t.rip)
    (a : DistanceVisit d r q g u y ta xs) (b : DistanceVisit d r q h v z tb ys) : ta = tb := by
  obtain ⟨ea,ua,_,da,_,ca,ma,fa,_⟩ := a
  obtain ⟨eb,ub,_,db,_,cb,mb,fb,_⟩ := b
  have responder := (request_inputs valid initial fa).1.trans (request_inputs valid other fb).1.symm
  have nodeA : readNodeId ua.mem l.output.base = decodedId r :=
    ca.resident.pub.node_id (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)
  have nodeB : readNodeId ub.mem l.output.base = decodedId r :=
    cb.resident.pub.node_id (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)
  have node := nodeA.trans nodeB.symm
  rw [ma,mb] at responder node
  have abi := X86_64.discv5_log_distance.equal.abi
  have pair := X86_64.discv5_log_distance.equal.publicTrace
  simp only [LogDistance.X86_64.requirements] at abi pair
  have stackA := (abi _ _ _ _ ea da).2.1
  have stackB := (abi _ _ _ _ eb db).2.1
  have sp := ca.sp.trans cb.sp.symm
  rw [stackA,stackB] at sp
  have cancel := congrArg (fun n : Address => n - 8) sp
  simp only [BitVec.add_sub_cancel] at cancel
  apply pair _ _ _ _ _ _ _ _ ea eb _ da db
  refine ⟨?_,rfl,rfl,cancel,?_,?_⟩
  · rw [pc]; rfl
  · rw [← da.2.1,← db.2.1,ca.pc,cb.pc,pc]
  · intro i hi
    exact ⟨same_id responder i hi,same_id node i hi⟩

end Discv5.NodesRecord.X86_64
