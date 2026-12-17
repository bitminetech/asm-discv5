import ImportedProofs.Discv5RequestEnd.X86_64Offset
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

def addressState (base : Address) (l : Layout) (_k : Fin 4) (s : Cpu) :=
  table base l.state s

def addressTrace (base work : Address) :=
  tableTrace base work

theorem address_run (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 43) s)
    (offset : s.regs.rax = (slotOffset k))
    (state : (byteView s.mem).read64 (l.scratch.base+8) = l.state)
    (guard : Guard initial s) :
    let t := addressState initial.rip l k s
    Replay initial.rip (continuation initial) s (addressTrace initial.rip l.scratch.base) t ∧
      Located l code initial (lookupArea l k).base (sitePC initial.rip 45) t ∧ (byteView t.mem) = (byteView s.mem) := by
  let t := addressState initial.rip l k s
  have word : s.mem.readSize .q (l.scratch.base+8) = l.state := by
    rw [byteView_read64]
    exact state
  obtain ⟨head,ct⟩ := table_run o.entry (h.cursor o guard) h.work word
  have step : Travel s t := by
    have pair (u v p q : Address) :
        Travel s (movePC (movePC s .r13 u p) .r13 v q) :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact pair l.state (l.state+s.regs.rax+238000) (sitePC initial.rip 44) (sitePC initial.rip 45)
  exact ⟨head,⟨step.pins h ct.pc,located (s := s) (j := k) initial.rip l.state offset⟩,step.data⟩

theorem active_test (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 45) s)
    (flag : (byteView s.mem).read64 (q+32) = i.lookup.active)
    (guard : Guard initial s) :
    let t := activeState initial.rip i.lookup.active s
    Replay initial.rip (continuation initial) s (activeTrace initial.rip q) t ∧
      Located l code initial q (sitePC initial.rip (activeNext i.lookup.active)) t ∧ (byteView t.mem) = (byteView s.mem) := by
  have word : s.mem.readSize .q (q+32) = i.lookup.active := by
    rw [byteView_read64]
    exact flag
  have path := (active_run o.entry (h.toPinned.cursor o guard) h.loc word (o.valid 60)).1
  obtain ⟨move,loc⟩ := travel_active s initial.rip i.lookup.active
  have pins := move.pins h.toPinned (u := sitePC initial.rip (activeNext i.lookup.active)) rfl
  exact ⟨path,⟨pins,loc.trans h.loc⟩,move.data⟩

end Discv5.RequestEnd.X86_64
