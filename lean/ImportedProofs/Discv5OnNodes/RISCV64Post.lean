import ImportedProofs.Discv5OnNodes.RISCV64Account
import ImportedProofs.Discv5OnNodes.Footprint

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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}

theorem visit_physical (g : Bounds l code) (v : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (post : NodesRecord.RISCV64.Returned e t)
    (area : OnPong.footprint l code q) (safe : NodesRecord.Outside (visitLayout l i j x) q)
    (free : ¬(visitLayout l i j x).stack.Contains q) :
    (ramView p t).read8 q = (ramView p s).read8 q := by
  have apart (b : Address) (hit : (visitLayout l i j x).stack.Contains b) :
      p.physical q ≠ p.physical b :=
    fun eq => free ((linear.unique q b area (visit_stack g v hit) eq).symm ▸ hit)
  apply congrArg (fun k => Option.getD k 0) (post.frame (p.physical q) ?_ ?_)
  · intro b eq
    obtain ⟨_,link,child,_⟩ := NodesRecord.Layout.stack_partition e.valid
    refine ⟨?_,?_,?_,fun h => apart b (child.2 b h) eq,fun h => apart b (link.2 b h) eq⟩
    · intro h
      have same := linear.unique q b area (.inr (.inr (.inr (.inr (.inl h.1))))) eq
      exact safe.work (same.symm ▸ h)
    · intro h
      have same := linear.unique q b area (.inr (.inr (.inr (.inl h.1)))) eq
      exact safe.state (same.symm ▸ h)
    · intro h
      have same := linear.unique q b area (.inr (.inr (.inr (.inr (.inr h))))) eq
      exact safe.actions (same.symm ▸ h)
  · intro b hit
    have saved : stack s = (visitLayout l i j x).saved := by
      rw [stack,e.header.sp,NodesRecord.Layout.saved,e.header.target]
      rfl
    rw [saved] at hit
    exact apart b ((NodesRecord.Layout.stack_partition e.valid).1.2 b hit)

theorem visit_post (g : Bounds l code) (v : Space l d (reserve l code))
    (linear : RequestDispatch.RISCV64.Linear p l (reserve l code))
    (core : Core (ramView p s) l d) (post : NodesRecord.RISCV64.Returned e t) :
    VisitPost l i d code j x (NodesRecord.RISCV64.expected e).action (ramView p s) (ramView p t) := by
  refine ⟨?_,?_,visit_queue v.valid core post.effects,
    (record_views p t).bounded (i := i) (j := j) (x := x) post.bounded⟩
  · intro a safe
    apply visit_physical g v linear post _ safe.1 safe.2.1
    exact .inr (.inr (.inr (safe.2.2.elim (fun h => .inr (.inl h)) Or.inl)))
  · intro a hit
    obtain ⟨outside,free⟩ := borrow_away g v e.valid hit
    exact visit_physical g v linear post (.inl (.inl (.inl hit))) outside free

end Discv5.OnNodes.RISCV64
