import ImportedProofs.Discv5RequestEnd.Eviction
import ImportedProofs.Discv5RequestEnd.ARM64SearchPost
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

variable {u : State}

theorem RemoveArgs.scratch (arg : RemoveArgs l q u) : Model.NodeRemove.ARM64.scratch u = l.scratch.base := by
  exact arg.first

theorem RemoveArgs.selected (arg : RemoveArgs l q u) : Model.NodeRemove.ARM64.removed u = q := by
  exact arg.second

theorem RemoveArgs.root (arg : RemoveArgs l q u) (data : Routing l i u.mem) :
    u.mem.read64 (Model.NodeRemove.ARM64.scratch u + 8#64) = l.state := by
  rw [arg.scratch]
  exact data.state

theorem RemoveArgs.table (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i u.mem) : Model.NodeRemove.ARM64.tableBase u = i.nodes := by
  rw [Model.NodeRemove.ARM64.tableBase,arg.root data,baseAddr]
  rfl

theorem RemoveArgs.index (o : Start l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i u.mem) (hit : peer i = some n) :
    Requirements.NodeRemove.ARM64.nodeIndex u = n := by
  rw [Requirements.NodeRemove.ARM64.nodeIndex,arg.selected,arg.table baseAddr data]
  exact node_index baseAddr o.space.valid (peer_bound hit).1

theorem RemoveArgs.routing (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i u.mem) (b : Nat) (small : b < NodeFind.slotCount) :
    Model.NodeRemove.ARM64.inputData u b = (i.peers b).routing := by
  rw [Model.NodeRemove.ARM64.inputData,arg.table baseAddr data]
  have added : u.mem.read64 (peerBase i b+120) =
      (i.peers b).added := by
    exact data.added b small
  suffices ∀ a b c x y z, a=x → b=y → c=z → Reference.NodeCount.Slot.mk a b c = ⟨x,y,z⟩ from
    this _ _ _ _ _ _ (data.marker b small) (data.bucket b small) added
  rintro _ _ _ _ _ _ rfl rfl rfl
  rfl

theorem RemoveArgs.result (o : Start l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i u.mem) (hit : peer i = some n) :
    Requirements.NodeRemove.ARM64.referenceWrites u = eviction i n := by
  have time : Model.NodeRemove.ARM64.currentTime u = i.now := by
    rw [Model.NodeRemove.ARM64.currentTime,arg.scratch]
    exact data.clock
  rw [Requirements.NodeRemove.ARM64.referenceWrites,arg.table baseAddr data,arg.index o baseAddr data hit,time]
  exact remove_peer hit (arg.routing baseAddr data)

end Discv5.RequestEnd.ARM64
