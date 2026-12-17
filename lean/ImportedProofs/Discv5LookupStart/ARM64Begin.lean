import ImportedProofs.Discv5LookupStart.ARM64Activate
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem begin_nodes (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.pc 35) s)
    (data : Scanned l i book d (reserve l code) k 0 s.mem)
    (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+8#64) 8 = true) :
    let t := nodes initial.pc l.state s
    Replay initial.pc (continuation initial) s (nodesTrace initial.pc l.scratch.base) t ∧
      Scan l code initial k 0 (sitePC initial.pc 38) t ∧ Scanned l i book d (reserve l code) k 0 t.mem := by
  have root := data.state.data.state
  have path := (nodes_run o.entry (h.toPinned.cursor o guard) h.work read root).1
  obtain ⟨move,loc⟩ := travel_nodes s initial.pc l.state
  have pins := move.pins h.toPinned (u := (sitePC initial.pc 38)) rfl
  refine ⟨path,⟨⟨pins,loc.trans h.loc⟩,?_,?_⟩,data⟩
  · rfl
  · rfl

end Discv5.LookupStart.ARM64
