import ImportedProofs.Discv5NodesRecord.X86_64Settled
import ImportedProofs.Discv5OnNodes.Append
import ImportedProofs.Discv5OnNodes.X86_64PassA
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open Discv5.EmitFound.X86_64
open SendMessage.Layout (atOffset)
open EthLib.Serialization.Rlp (Item)
variable {r : ENRDecode.CheckedRecord} {u : Nat} {x : Item}

theorem emit_append (v : l.actions.Valid)
    (entry : ∃ g, EmitFound.X86_64.Entry g l.actions.bytes s)
    (buf : Action.X86_64.buffer s = l.actions.base)
    (cap : Action.X86_64.capacity s = l.actions.bytes)
    (used : Action.X86_64.used s = u)
    (queue : QueueAt l (byteView s.mem) u) (result : EmitFound.X86_64.Result s t r.record) :
    Appended l u (nextUsed u (EmitFound.reference l.actions.bytes u (idBytes s) r.record))
      (byteView s.mem) (byteView t.mem) := by
  obtain ⟨g,entry⟩ := entry
  have sep := entry.stacksApart _ List.mem_cons_self
  rw [Action.X86_64.loan,buf,cap] at sep
  have safe (a : Address) (hit : l.actions.Contains a) : ¬ LocalWrite s a :=
    fun bad => bad.elim (fun k => sep.1 a hit k) (fun k => sep.2 a hit k)
  rw [EmitFound.X86_64.Result,cap,used] at result
  cases status : EmitFound.reference l.actions.bytes u (idBytes s) r.record with
  | none =>
    rw [status] at result
    exact queue.same ⟨v,fun a hit => result a (safe a hit)⟩
  | some recd =>
    rw [status] at result
    obtain ⟨pub,frame⟩ := result
    obtain ⟨pos,_,delta,fit,_⟩ := emitted_size queue status
    refine appended_of_emitted v queue status ?_ ?_
    · intro a hit lt away
      apply frame a (safe a hit)
      · rw [actionBytes,Action.X86_64.output,buf,used]
        exact prefix_away v (by omega) _ lt
      · rw [usedWord,Action.X86_64.countField,buf]
        exact away
    · have count := pub.1
      rw [usedWord,Action.X86_64.countField,buf] at count
      rw [← byteView_read64]
      exact count

end Discv5.OnNodes.X86_64
