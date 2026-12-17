import ImportedProofs.Discv5NodesRecord.ARM64Settled
import ImportedProofs.Discv5OnNodes.Append
import ImportedProofs.Discv5OnNodes.ARM64PassA
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open Discv5.EmitFound.ARM64
open SendMessage.Layout (atOffset)
open EthLib.Serialization.Rlp (Item)
variable {r : ENRDecode.CheckedRecord} {u : Nat} {x : Item}

theorem emit_append (v : l.actions.Valid)
    (entry : EmitFound.ARM64.Entry l.actions.bytes s)
    (buf : Action.ARM64.buffer s = l.actions.base)
    (cap : Action.ARM64.capacity s = l.actions.bytes)
    (used : Action.ARM64.used s = u)
    (queue : QueueAt l s.mem u) (result : EmitFound.ARM64.Result s t r.record) :
    Appended l u (nextUsed u (EmitFound.reference l.actions.bytes u (idBytes s) r.record))
      s.mem t.mem := by
  have sep := entry.stacksApart _ List.mem_cons_self
  rw [Action.ARM64.loan,buf,cap] at sep
  have safe (a : Address) (hit : l.actions.Contains a) : ¬ LocalWrite s a :=
    fun bad => bad.elim (fun k => sep.1 a hit k) (fun k => sep.2 a hit k)
  rw [EmitFound.ARM64.Result,cap,used] at result
  cases status : EmitFound.reference l.actions.bytes u (idBytes s) r.record with
  | none =>
    rw [status] at result
    exact queue.same ⟨v,fun a hit => Crypto.ARM64.Imported.read8_of_cell a (result a (safe a hit))⟩
  | some recd =>
    rw [status] at result
    obtain ⟨pub,frame⟩ := result
    obtain ⟨pos,_,delta,fit,_⟩ := emitted_size queue status
    refine appended_of_emitted v queue status ?_ ?_
    · intro a hit lt away
      apply Crypto.ARM64.Imported.read8_of_cell a
      apply frame a (safe a hit)
      · rw [actionBytes,Action.ARM64.output,buf,used]
        exact prefix_away v (by omega) _ lt
      · rw [usedWord,Action.ARM64.countField,buf]
        exact away
    · have count := pub.1
      rw [usedWord,Action.ARM64.countField,buf] at count
      exact count

end Discv5.OnNodes.ARM64
