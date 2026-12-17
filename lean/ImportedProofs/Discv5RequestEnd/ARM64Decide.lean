import ImportedProofs.Discv5RequestEnd.ARM64Bad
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

def tested (base : Address) (v : BitVec 8) (s : State) :=
  liveTestState base v (liveState base v s)

def testedTrace (base q : Address) :=
  liveTrace base q ++ [mark base 31]

private theorem tested_pc : ∀ v : BitVec 8,
    liveTestTarget v = if v = 0 then 34 else 32 := by
  decide +kernel

theorem test_life (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.pc 30) s)
    (arg : s.readReg64 (.gpr 9) = (raised (i.peers n).failures))
    (value : s.mem.read8 ((peerBase i n)+106) = (i.peers n).live)
    (guard : Guard initial s)
    (read : s.mem.canRead ((peerBase i n)+106) 1 = true) :
    let t := tested initial.pc (i.peers n).live s
    Replay initial.pc (continuation initial) s (testedTrace initial.pc (peerBase i n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.pc (if (i.peers n).live = 0 then 34 else 32)) t ∧
      t.readReg64 (.gpr 9) = (raised (i.peers n).failures) ∧ t.mem = s.mem := by
  let t := tested initial.pc (i.peers n).live s
  rw [← tested_pc]
  obtain ⟨head,cu⟩ := live_run o.entry (h.toPinned.cursor o guard) h.loc read value
  obtain ⟨tail,ct⟩ := liveTest_run (v := (i.peers n).live) o.entry cu rfl
  have move : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨head.append tail,⟨move.pins h.toPinned ct.pc,h.loc⟩,arg,move.data⟩

theorem test_limit (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.pc 32) s)
    (arg : s.readReg64 (.gpr 9) = (raised (i.peers n).failures)) (guard : Guard initial s) :
    let t := thresholdState initial.pc (i.peers n).failures s
    Replay initial.pc (continuation initial) s (thresholdTrace initial.pc) t ∧
      Located l code initial (peerBase i n) (sitePC initial.pc (thresholdTarget (i.peers n).failures)) t ∧
      t.mem = s.mem := by
  let t := thresholdState initial.pc (i.peers n).failures s
  obtain ⟨path,ct⟩ := threshold_run o.entry (h.toPinned.cursor o guard) arg
  have step : Travel s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned ct.pc,h.loc⟩,step.data⟩

end Discv5.RequestEnd.ARM64
