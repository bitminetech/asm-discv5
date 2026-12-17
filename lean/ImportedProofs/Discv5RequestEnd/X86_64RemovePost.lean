import ImportedProofs.Discv5RequestEnd.X86_64RemoveReturn
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_post {u : Cpu} {authr : Requirements.NodeRemove.X86_64.Authority} {ys} (o : Start l i book d code initial)
    (parent : Located l code initial (peerBase i n) (sitePC initial.rip 35) s)
    (call : Handoff l code s u (childPC initial.rip .node_remove) (sitePC initial.rip 38))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (byteView s.mem)) (hit : peer i = some n)
    (entry : Requirements.NodeRemove.X86_64.Entry authr u)
    (run : Requirements.NodeRemove.X86_64.Completed u t ys) :
    Pinned l code initial (sitePC initial.rip 38) t ∧ Writes l (byteView s.mem) (byteView t.mem) (eviction i n) := by
  have before := data.same baseAddr o.space call.setup.same
  have value := X86_64.discv5_node_remove.equal.reference authr u t ys entry run
  rw [arg.result o baseAddr before hit] at value
  have applied : Applied l code (byteView u.mem) (byteView t.mem) (eviction i n) := by
    rw [value]
    exact apply_eviction o _ u.mem (eviction_cells baseAddr o.space.valid hit)
  have done := call.resume (remove_return entry run) applied.saved
  exact ⟨done.pins parent.toPinned,Writes.pre call.setup.same applied.written⟩

end Discv5.RequestEnd.X86_64
