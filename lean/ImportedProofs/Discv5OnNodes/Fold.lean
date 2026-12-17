import ImportedProofs.Discv5ENRDecode.Reference
import ImportedProofs.Discv5OnNodes.PrefixItems
import ImportedProofs.Discv5OnNodes.Append
import ImportedProofs.Discv5OnNodes.KeyStep

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


def consider (a : NodesRecord.Input) (x : Item) : NodesRecord.Input :=
  let out := NodesRecord.reference ENRDecode.decompressKey ENRDecode.verifySignature a x
  { a with lookup := out.lookup, used := nextUsed a.used out.action }

def accumulated (a : NodesRecord.Input) (q : Query) (j : Nat) :=
  (prefixItems q j).foldl consider a

variable {a b : NodesRecord.Input} {q : Query} {j : Nat} {x : Item}

theorem Child.accumulate (h : Child q j x) (a : NodesRecord.Input) :
    accumulated a q (j + subtreeRecords x) = consider (accumulated a q j) x := by
  rw [accumulated,h.prefix,List.foldl_append]
  rfl

theorem accumulated_request (a : NodesRecord.Input) (q : Query) (j : Nat) :
    (accumulated a q j).request = a.request := by
  unfold accumulated
  generalize prefixItems q j = xs
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem RecordAgreement.follow (h : RecordAgreement a b) (x : Item) :
    RecordAgreement (consider a x) (consider b x) := by
  have step := h.step ENRDecode.decompressKey ENRDecode.verifySignature x
  refine ⟨h.localId,h.request,step.keys,h.capacity,?_⟩
  simp only [consider,step.action,h.used]

theorem RecordAgreement.accumulate (h : RecordAgreement a b) (q : Query) (j : Nat) :
    RecordAgreement (accumulated a q j) (accumulated b q j) := by
  unfold accumulated
  generalize prefixItems q j = xs
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.follow x)

end Discv5.OnNodes
