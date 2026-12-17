import ImportedProofs.Discv5NodesRecord.RISCV64Settled
import ImportedProofs.Discv5OnNodes.Append
import ImportedProofs.Discv5OnNodes.RISCV64PassA
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open Discv5.EmitFound.RISCV64
open SendMessage.Layout (atOffset)
open EthLib.Serialization.Rlp (Item)
variable {r : ENRDecode.CheckedRecord} {u : Nat} {x : Item}

theorem emit_append (v : l.actions.Valid)
    (h : (visitLayout l i j x).Valid)
    (cache : Cache p s r.record)
    (entry : EmitFound.RISCV64.Entry p l.actions.bytes s base)
    (buf : Action.RISCV64.buffer p s = l.actions.base)
    (cap : Action.RISCV64.capacity p s = l.actions.bytes)
    (used : Action.RISCV64.used p s = u)
    (queue : QueueAt l (ramView p s) u) (result : EmitFound.RISCV64.Result p s t r.record) :
    Appended l u (nextUsed u (EmitFound.reference l.actions.bytes u (targetContents p s) r.record))
      (ramView p s) (ramView p t) := by
  have loan : Action.RISCV64.bufferLoan p s = native l.actions := by
    rw [Action.RISCV64.bufferLoan,buf,cap]; rfl
  have writable (a : Address) (hit : l.actions.Contains a) : CanWrite p s a :=
    .inr (loan.symm ▸ (show (native l.actions).Contains a from hit))
  have safe (a : Address) (hit : l.actions.Contains a) : ¬ privatePhysical p s (p.physical a) := by
    rintro ⟨b,stack,eq⟩
    have same := entry.platform.writeDistinct b a (.inl stack) (writable a hit) eq
    subst b
    exact (entry.stackApart a stack).2.2 (by rw [loan]; exact hit)
  rw [EmitFound.RISCV64.Result,expected,cap,used] at result
  cases status : EmitFound.reference l.actions.bytes u (targetContents p s) r.record with
  | none =>
    rw [status] at result
    exact queue.same ⟨v,fun a hit => congrArg (fun b => Option.getD b 0) (result _ (safe a hit))⟩
  | some recd =>
    rw [status] at result
    obtain ⟨pub,frame⟩ := result
    obtain ⟨pos,_,delta,fit,_⟩ := emitted_size queue status
    refine appended_of_emitted v queue status ?_ ?_
    · intro a hit lt away
      apply congrArg (fun b => Option.getD b 0) (frame _ (safe a hit) ?_)
      rintro ⟨b,write,eq⟩
      have inside : l.actions.Contains b := by
        rcases write with output | count
        · obtain ⟨wire,encoded,len,_⟩ := cache.encoded
          have room := NodesRecord.action_space (r := r) h encoded status
          rw [outputRegion,Action.RISCV64.output,buf,used,← len] at output
          exact room.2 b output
        · rw [countRegion,Action.RISCV64.countField,buf] at count
          exact (NodesRecord.count_space h).2 b count
      have same := entry.platform.writeDistinct b a (writable b inside) (writable a hit) eq
      subst b
      rcases write with output | count
      · rw [outputRegion,Action.RISCV64.output,buf,used] at output
        exact prefix_away v (by omega) _ lt output
      · rw [countRegion,Action.RISCV64.countField,buf] at count
        exact away count
    · have count := pub.1
      rw [countRegion,Action.RISCV64.countField,buf] at count
      rw [view_word]
      exact count

end Discv5.OnNodes.RISCV64
