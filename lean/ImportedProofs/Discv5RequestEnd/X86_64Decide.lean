import ImportedProofs.Discv5RequestEnd.X86_64Bad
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

def tested (base : Address) (v : BitVec 8) (s : Cpu) :=
  liveState base v s

def testedTrace (base q : Address) :=
  liveTrace base q

private theorem tested_pc : ∀ v : BitVec 8,
    liveTarget v = if v = 0 then 35 else 33 := by
  decide +kernel

theorem test_life (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.rip 31) s)
    (arg : s.regs.rax = (raised (i.peers n).failures))
    (value : (byteView s.mem).read8 ((peerBase i n)+106) = (i.peers n).live)
    (guard : Guard initial s) :
    let t := tested initial.rip (i.peers n).live s
    Replay initial.rip (continuation initial) s (testedTrace initial.rip (peerBase i n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.rip (if (i.peers n).live = 0 then 35 else 33)) t ∧
      t.regs.rax = (raised (i.peers n).failures) ∧ (byteView t.mem) = (byteView s.mem) := by
  let t := tested initial.rip (i.peers n).live s
  rw [← tested_pc]
  obtain ⟨path,ct⟩ := live_run (v := (i.peers n).live) o.entry (h.toPinned.cursor o guard) h.loc value (o.valid 35)
  have move : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨move.pins h.toPinned ct.pc,h.loc⟩,arg,move.data⟩

theorem test_limit (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.rip 33) s)
    (arg : s.regs.rax = (raised (i.peers n).failures)) (guard : Guard initial s) :
    let t := thresholdState initial.rip (i.peers n).failures s
    Replay initial.rip (continuation initial) s (thresholdTrace initial.rip) t ∧
      Located l code initial (peerBase i n) (sitePC initial.rip (thresholdTarget (i.peers n).failures)) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  let t := thresholdState initial.rip (i.peers n).failures s
  obtain ⟨path,ct⟩ := threshold_run o.entry (h.toPinned.cursor o guard) arg (o.valid 60)
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned ct.pc,h.loc⟩,step.data⟩

end Discv5.RequestEnd.X86_64
