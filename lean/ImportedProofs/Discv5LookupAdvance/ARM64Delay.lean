import ImportedProofs.Discv5LookupAdvance.ARM64Inspect
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem limit_choice {n : Nat} (fit : n ≤ 16) :
    limitNext (BitVec.ofNat 64 n) = if 3 ≤ n then 61 else 46 := by
  simp [limitNext,small_word fit]

theorem forward (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.pc 62) s)
    (guard : Guard initial s) :
    let t := askStep initial.pc s
    Replay initial.pc (continuation initial) s (askStepTrace initial.pc) t ∧
      Searching l i code initial (j.val+1) progress (sitePC initial.pc 35) t ∧
      t.mem = s.mem := by
  obtain ⟨path,ct⟩ := askStep_run o.entry (h.toPinned.cursor o guard)
  have keep := travel_askStep s initial.pc
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,?_,h.totalReg,h.heldReg⟩,rfl⟩
  change s.readReg64 (.gpr 21) + 1#64 = BitVec.ofNat 64 (j.val+1)
  rw [h.posReg,next_word]

theorem hold (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.pc 61) s)
    (guard : Guard initial s) :
    let t := delayed initial.pc s
    Replay initial.pc (continuation initial) s (delayedTrace initial.pc) t ∧
      Searching l i code initial j.val progress.defer (sitePC initial.pc 62) t ∧
      t.mem = s.mem := by
  obtain ⟨path,ct⟩ := delayed_run o.entry (h.toPinned.cursor o guard)
  have keep := travel_delayed s initial.pc
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,h.posReg,h.totalReg,?_⟩,rfl⟩
  change s.readReg64 (.gpr 23) + 1#64 = BitVec.ofNat 64 (progress.held+1)
  rw [h.heldReg,next_word]

theorem send_more (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.pc 59) s)
    (guard : Guard initial s) :
    let t := launched initial.pc s
    Replay initial.pc (continuation initial) s (launchedTrace initial.pc) t ∧
      Searching l i code initial j.val {progress with pending := progress.pending+1} (sitePC initial.pc 62) t ∧
      t.mem = s.mem := by
  obtain ⟨path,ct⟩ := launched_run o.entry (h.toPinned.cursor o guard)
  have keep := travel_launched s initial.pc
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,h.posReg,?_,h.heldReg⟩,rfl⟩
  change s.readReg64 (.gpr 20) + 1#64 = BitVec.ofNat 64 (progress.pending+1)
  rw [h.totalReg,next_word]

end Discv5.LookupAdvance.ARM64
