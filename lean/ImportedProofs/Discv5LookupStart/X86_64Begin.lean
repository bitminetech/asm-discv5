import ImportedProofs.Discv5LookupStart.X86_64Activate
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem begin_nodes (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 30) s)
    (data : Scanned l i book d (reserve l code) k 0 (byteView s.mem))
    (guard : Guard initial s) :
    let t := nodes initial.rip l.state s
    Replay initial.rip (continuation initial) s (nodesTrace initial.rip l.scratch.base) t ∧
      Scan l code initial k 0 (sitePC initial.rip 33) t ∧ Scanned l i book d (reserve l code) k 0 (byteView t.mem) := by
  have root := data.state.data.state
  rw [← byteView_read64] at root
  have path := (nodes_run o.entry (h.toPinned.cursor o guard) h.work root).1
  obtain ⟨move,loc⟩ := travel_nodes s initial.rip l.state
  have pins := move.pins h.toPinned (u := (sitePC initial.rip 33)) rfl
  refine ⟨path,⟨⟨pins,loc.trans h.loc⟩,?_,?_⟩,data⟩
  · rfl
  · rfl

end Discv5.LookupStart.X86_64
