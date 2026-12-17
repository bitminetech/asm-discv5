import ImportedProofs.Discv5RequestEnd.Eviction
import ImportedProofs.Discv5RequestEnd.X86_64SearchPost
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

variable {u : Cpu}

theorem RemoveArgs.scratch (arg : RemoveArgs l q u) : Model.NodeRemove.X86_64.scratch u = l.scratch.base := by
  exact arg.first

theorem RemoveArgs.selected (arg : RemoveArgs l q u) : Model.NodeRemove.X86_64.removed u = q := by
  exact arg.second

theorem RemoveArgs.root (arg : RemoveArgs l q u) (data : Routing l i (byteView u.mem)) :
    u.mem.readSize .q (u.regs.rdi + 8) = l.state := by
  rw [byteView_read64,arg.first]
  exact data.state

theorem RemoveArgs.table (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (byteView u.mem)) : Model.NodeRemove.X86_64.tableBase u = i.nodes := by
  rw [Model.NodeRemove.X86_64.tableBase,arg.root data,baseAddr]

theorem RemoveArgs.index (o : Start l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i (byteView u.mem)) (hit : peer i = some n) :
    Requirements.NodeRemove.X86_64.nodeIndex u = n := by
  rw [Requirements.NodeRemove.X86_64.nodeIndex,arg.selected,arg.table baseAddr data]
  exact node_index baseAddr o.space.valid (peer_bound hit).1

theorem RemoveArgs.routing (arg : RemoveArgs l q u) (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (byteView u.mem)) (b : Nat) (small : b < NodeFind.slotCount) :
    Model.NodeRemove.X86_64.inputData u b = (i.peers b).routing := by
  rw [Model.NodeRemove.X86_64.inputData,arg.table baseAddr data]
  have added : u.mem.readSize .q (peerBase i b+120) =
      (i.peers b).added := by
    rw [byteView_read64]
    exact data.added b small
  suffices ∀ a b c x y z, a=x → b=y → c=z → Reference.NodeCount.Slot.mk a b c = ⟨x,y,z⟩ from
    this _ _ _ _ _ _ (data.marker b small) (data.bucket b small) added
  rintro _ _ _ _ _ _ rfl rfl rfl
  rfl

theorem RemoveArgs.result (o : Start l i book d code initial) (arg : RemoveArgs l (peerBase i n) u)
    (baseAddr : i.nodes = l.state+2096) (data : Routing l i (byteView u.mem)) (hit : peer i = some n) :
    Requirements.NodeRemove.X86_64.referenceWrites u = eviction i n := by
  have time : Model.NodeRemove.X86_64.currentTime u = i.now := by
    rw [Model.NodeRemove.X86_64.currentTime,byteView_read64,arg.scratch]
    exact data.clock
  rw [Requirements.NodeRemove.X86_64.referenceWrites,arg.table baseAddr data,arg.index o baseAddr data hit,time]
  exact remove_peer hit (arg.routing baseAddr data)

end Discv5.RequestEnd.X86_64
