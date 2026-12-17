import ImportedProofs.Discv5RequestEnd.ARM64RemoveEntry
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem apply_eviction (o : Start l i book d code initial) (xs : List Reference.NodeRemove.Store)
    (m : Memory) (ok : ∀ w ∈ xs, Permitted l i w) :
    Applied l code m (xs.foldl Model.NodeRemove.ARM64.applyStore m) xs := by
  induction xs generalizing m with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons w xs ih =>
    have next := ih (Model.NodeRemove.ARM64.applyStore m w) (fun z hz => ok z (.tail _ hz))
    refine Applied.append (xs := [w]) ?_ next
    cases ok w (.head _) with
    | @byte q v area =>
      apply Applied.octet o.space area
      have h := RequestDispatch.ARM64.store1 (l := l) (code := reserve l code) m q (v.zeroExtend 64)
      rw [show (v.zeroExtend 64).truncate 8 = v by simp [BitVec.zeroExtend,BitVec.truncate]] at h
      exact h
    | @word a v small area =>
      apply Applied.word o.space area
      exact RequestDispatch.ARM64.store8 m _ v

end Discv5.RequestEnd.ARM64
