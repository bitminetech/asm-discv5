import ImportedProofs.Discv5RequestEnd.Eviction
import ImportedProofs.Discv5RequestEnd.RISCV64SearchPost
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

variable {u : Machine}

def removalMap (p : Placement) : Model.NodeRemove.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.readable,p.writable⟩

theorem RemoveArgs.scratch (arg : RemoveArgs l q u) : Model.NodeRemove.RISCV64.scratch u = l.scratch.base := by
  rw [Model.NodeRemove.RISCV64.scratch,arg.first]; rfl

theorem RemoveArgs.selected (arg : RemoveArgs l q u) : Model.NodeRemove.RISCV64.removed u = q := by
  rw [Model.NodeRemove.RISCV64.removed,arg.second]; rfl

theorem RemoveArgs.root (arg : RemoveArgs l q u) (data : Routing l i (ramView p u)) :
    mappedBytes ((removalMap p).mapping u) (Model.NodeRemove.RISCV64.scratchRead u) 8 = l.state := by
  change mappedBytes (view p u) (Model.NodeRemove.RISCV64.scratch u + 8#64) 8 = _
  rw [← view_word,arg.scratch]
  exact data.state

theorem RemoveArgs.table (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (ramView p u)) : Model.NodeRemove.RISCV64.tableBase ((removalMap p).mapping u) u = i.nodes := by
  rw [Model.NodeRemove.RISCV64.tableBase,arg.root data,baseAddr]
  rfl

theorem RemoveArgs.index (o : Start p base l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i (ramView p u)) (hit : peer i = some n) :
    Requirements.NodeRemove.RISCV64.nodeIndex (removalMap p) u = n := by
  rw [Requirements.NodeRemove.RISCV64.nodeIndex,arg.selected,arg.table baseAddr data]
  exact node_index baseAddr o.space.valid (peer_bound hit).1

theorem RemoveArgs.routing (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (ramView p u)) (b : Nat) (small : b < NodeFind.slotCount) :
    Model.NodeRemove.RISCV64.inputData (removalMap p) u b = (i.peers b).routing := by
  rw [Model.NodeRemove.RISCV64.inputData,arg.table baseAddr data]
  have added : mappedBytes (view p u) (peerBase i b+120) 8 =
      (i.peers b).added := by
    rw [← view_word]
    exact data.added b small
  suffices ∀ a b c x y z, a=x → b=y → c=z → Reference.NodeCount.Slot.mk a b c = ⟨x,y,z⟩ from
    this _ _ _ _ _ _ (data.marker b small) (data.bucket b small) added
  rintro _ _ _ _ _ _ rfl rfl rfl
  rfl

theorem RemoveArgs.result (o : Start p base l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i (ramView p u)) (hit : peer i = some n) :
    Requirements.NodeRemove.RISCV64.referenceWrites (removalMap p) u = eviction i n := by
  have time : Model.NodeRemove.RISCV64.currentTime (removalMap p) u = i.now := by
    change mappedBytes (view p u) (Model.NodeRemove.RISCV64.scratch u + 24#64) 8 = _
    rw [← view_word,arg.scratch]
    exact data.clock
  rw [Requirements.NodeRemove.RISCV64.referenceWrites,arg.table baseAddr data,arg.index o baseAddr data hit,time]
  exact remove_peer hit (arg.routing baseAddr data)

end Discv5.RequestEnd.RISCV64
