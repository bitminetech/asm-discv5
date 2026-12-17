import ImportedProofs.Discv5LookupStart.ARM64Travel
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

theorem read_active (o : Start l i book d code initial)
    (h : Search l code initial k.val (sitePC initial.pc 16) s)
    (flag : s.mem.read64 ((lookupArea l k).base+32) = (i.active k))
    (guard : Guard initial s) (grant : s.mem.canRead ((lookupArea l k).base+32) 8 = true) :
    let t := activeState initial.pc (i.active k) s
    Replay initial.pc (continuation initial) s (activeTrace initial.pc (lookupArea l k).base) t ∧
      Search l code initial k.val (sitePC initial.pc (activeNext (i.active k))) t ∧
      t.mem = s.mem := by
  have path := (active_run o.entry (h.toPinned.cursor o guard) h.loc grant flag).1
  obtain ⟨move,loc,count⟩ := travel_activeState s initial.pc (i.active k)
  have pins := move.pins h.toPinned (u := sitePC initial.pc (activeNext (i.active k))) rfl
  exact ⟨path,⟨pins,loc.trans h.loc,count.trans h.count⟩,move.data⟩

theorem read_marker (o : Start l i book d code initial)
    (h : Scan l code initial k n (sitePC initial.pc 38) s)
    (flag : s.mem.read8 ((memberArea l n).base+104) = (i.nodes n).marker)
    (guard : Guard initial s) (grant : s.mem.canRead ((memberArea l n).base+104) 1 = true) :
    let t := marked initial.pc (i.nodes n).marker s
    Replay initial.pc (continuation initial) s (markerTrace initial.pc (memberArea l n).base) t ∧
      Scan l code initial k n (sitePC initial.pc (markerTarget (i.nodes n).marker)) t ∧
      t.mem = s.mem := by
  have path := (marker_run o.entry (h.toPinned.cursor o guard) h.node grant flag).1
  obtain ⟨move,loc,node,count⟩ := travel_marked s initial.pc (i.nodes n).marker
  have pins := move.pins h.toPinned (u := sitePC initial.pc (markerTarget (i.nodes n).marker)) rfl
  exact ⟨path,⟨⟨pins,loc.trans h.loc⟩,node.trans h.node,count.trans h.count⟩,move.data⟩

end Discv5.LookupStart.ARM64
