import Equal.Discv5NodesSendRISCV64
import ImportedProofs.Discv5NodesPack.Message

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {v : Machine} {e : Trace}

theorem retains_pack (h : Interface base r c initial) (run : Execution base c initial e v) :
    NodesPack.Stable l (ramView p initial) (ramView p v) := by
  obtain ⟨m,z,here,child,body,same⟩ := (decompose h run).reply
  obtain ⟨_,_,_,_,_,first⟩ := h.replyStep here
  obtain ⟨u,w,path⟩ := (Reply.RISCV64.decompose child.env body).1
  have o := child.env.origin
  have second := o.retains (o.enter child.env.finish) path.finish
  have third := (SendMessage.RISCV64.private_frame path.entry.call path.send).2
  intro q hit
  have eq : ramView p v = ramView p w := by
    unfold ramView view
    simp only [same,path.memory]
  rw [eq]
  exact (third q hit).trans ((second.retained q hit).trans (first.retained q hit))

end Discv5.NodesSend.RISCV64
