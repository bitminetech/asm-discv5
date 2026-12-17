import ImportedProofs.Discv5RequestEnd.ARM64Offset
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

def addressState (base : Address) (l : Layout) (k : Fin 4) (s : State) :=
  update (table base l.state s) 22 (lookupArea l k).base (sitePC base 50)

def addressTrace (base work : Address) :=
  tableTrace base work ++ [mark base 49]

theorem address_run (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 43) s)
    (offset : s.readReg64 (.gpr 9) = (slotOffset k))
    (state : s.mem.read64 (l.scratch.base+8) = l.state)
    (guard : Guard initial s)
    (grant : s.mem.canRead (l.scratch.base+8) 8 = true) :
    let t := addressState initial.pc l k s
    Replay initial.pc (continuation initial) s (addressTrace initial.pc l.scratch.base) t ∧
      Located l code initial (lookupArea l k).base (sitePC initial.pc 50) t ∧ t.mem = s.mem := by
  let t := addressState initial.pc l k s
  obtain ⟨head,cu⟩ := table_run o.entry (h.cursor o guard) h.work grant state
  obtain ⟨tail,ct⟩ := locate_run (root := l.state) (j := k) o.entry cu rfl offset
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,⟨step.pins h ct.pc,rfl⟩,step.data⟩

theorem active_test (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 50) s)
    (flag : s.mem.read64 (q+32) = i.lookup.active)
    (guard : Guard initial s)
    (grant : s.mem.canRead (q+32) 8 = true) :
    let t := activeState initial.pc i.lookup.active s
    Replay initial.pc (continuation initial) s (activeTrace initial.pc q) t ∧
      Located l code initial q (sitePC initial.pc (activeNext i.lookup.active)) t ∧ t.mem = s.mem := by
  have path := (active_run o.entry (h.toPinned.cursor o guard) h.loc grant flag).1
  obtain ⟨move,loc⟩ := travel_active s initial.pc i.lookup.active
  have pins := move.pins h.toPinned (u := sitePC initial.pc (activeNext i.lookup.active)) rfl
  exact ⟨path,⟨pins,loc.trans h.loc⟩,move.data⟩

end Discv5.RequestEnd.ARM64
