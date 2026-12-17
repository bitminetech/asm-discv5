import ImportedProofs.Discv5LookupStart.X86_64Travel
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

theorem read_active (o : Start l i book d code initial)
    (h : Search l code initial k.val (sitePC initial.rip 12) s)
    (flag : (byteView s.mem).read64 ((lookupArea l k).base+32) = (i.active k))
    (guard : Guard initial s) :
    let t := activeState initial.rip (i.active k) s
    Replay initial.rip (continuation initial) s (activeTrace initial.rip (lookupArea l k).base) t ∧
      Search l code initial k.val (sitePC initial.rip (activeNext (i.active k))) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  have word : s.mem.readSize .q ((lookupArea l k).base+32) = (i.active k) := by
    rw [byteView_read64]
    exact flag
  have path := (active_run o.entry (h.toPinned.cursor o guard) h.loc word (o.valid 22)).1
  obtain ⟨move,loc,count⟩ := travel_activeState s initial.rip (i.active k)
  have pins := move.pins h.toPinned (u := sitePC initial.rip (activeNext (i.active k))) rfl
  exact ⟨path,⟨pins,loc.trans h.loc,count.trans h.count⟩,move.data⟩

theorem read_marker (o : Start l i book d code initial)
    (h : Scan l code initial k n (sitePC initial.rip 33) s)
    (flag : (byteView s.mem).read8 ((memberArea l n).base+104) = (i.nodes n).marker)
    (guard : Guard initial s) :
    let t := marked initial.rip (i.nodes n).marker s
    Replay initial.rip (continuation initial) s (markerTrace initial.rip (memberArea l n).base) t ∧
      Scan l code initial k n (sitePC initial.rip (markerTarget (i.nodes n).marker)) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  have path := (marker_run o.entry (h.toPinned.cursor o guard) h.node flag (o.valid 39)).1
  obtain ⟨move,loc,node,count⟩ := travel_marked s initial.rip (i.nodes n).marker
  have pins := move.pins h.toPinned (u := sitePC initial.rip (markerTarget (i.nodes n).marker)) rfl
  exact ⟨path,⟨⟨pins,loc.trans h.loc⟩,node.trans h.node,count.trans h.count⟩,move.data⟩

end Discv5.LookupStart.X86_64
