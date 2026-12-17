import ImportedProofs.Discv5RequestEnd.RISCV64RemoveReturn
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem remove_post {u : Machine} {ys} (o : Start p base l i book d code initial)
    (parent : Located p base l code initial (peerBase i n) (sitePC base 41) s)
    (call : Handoff p l code s u (childPC base .node_remove) (sitePC base 44))
    (arg : RemoveArgs l (peerBase i n) u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (ramView p s)) (hit : peer i = some n)
    (entry : Requirements.NodeRemove.RISCV64.Entry (removalMap p) u)
    (run : Requirements.NodeRemove.RISCV64.Completed u t ys) :
    Pinned p base l code initial (sitePC base 44) t ∧ Writes l (ramView p s) (ramView p t) (eviction i n) := by
  have before := data.same baseAddr o.space call.setup.same
  have value := RISCV64.discv5_node_remove.equal.reference (removalMap p) u t ys entry run
  rw [arg.result o baseAddr before hit] at value
  have applied : Applied l code (ramView p u) (ramView p t) (eviction i n) := by
    unfold ramView view
    rw [value]
    exact apply_eviction o baseAddr _ u (eviction_cells baseAddr o.space.valid hit)
  have done := call.resume (remove_return entry run) applied.saved
  exact ⟨done.pins parent.toPinned,Writes.pre call.setup.same applied.written⟩

end Discv5.RequestEnd.RISCV64
