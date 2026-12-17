import ImportedProofs.Discv5RequestEnd.ARM64RemoveReturn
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

theorem remove_post {u : State} {ys} (o : Start l i book d code initial)
    (parent : Located l code initial (peerBase i n) (sitePC initial.pc 34) s)
    (call : Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i s.mem) (hit : peer i = some n)
    (entry : Requirements.NodeRemove.ARM64.Entry u)
    (run : Requirements.NodeRemove.ARM64.Completed u t ys) :
    Pinned l code initial (sitePC initial.pc 37) t ∧ Writes l s.mem t.mem (eviction i n) := by
  have before := data.same baseAddr o.space call.setup.same
  have value := ARM64.discv5_node_remove.equal.reference u t ys entry run
  rw [arg.result o baseAddr before hit] at value
  have applied : Applied l code u.mem t.mem (eviction i n) := by
    rw [value]
    exact apply_eviction o _ u.mem (eviction_cells baseAddr o.space.valid hit)
  have done := call.resume (remove_return entry run) applied.saved
  exact ⟨done.pins parent.toPinned,Writes.pre call.setup.same applied.written⟩

end Discv5.RequestEnd.ARM64
