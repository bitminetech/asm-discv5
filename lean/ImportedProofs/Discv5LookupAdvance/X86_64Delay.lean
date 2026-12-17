import ImportedProofs.Discv5LookupAdvance.X86_64Inspect
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem limit_choice {n : Nat} (fit : n ≤ 16) :
    limitNext (BitVec.ofNat 64 n) = if 3 ≤ n then 56 else 40 := by
  simp [limitNext,small_word fit]

theorem forward (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.rip 57) s)
    (guard : Guard initial s) :
    let t := askStep initial.rip s
    Replay initial.rip (continuation initial) s (askStepTrace initial.rip) t ∧
      Searching l i code initial (j.val+1) progress (sitePC initial.rip 32) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨path,ct⟩ := askStep_run o.entry (h.toPinned.cursor o guard) (o.valid 32)
  have keep := travel_askStep s initial.rip
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,?_,h.totalReg,h.heldReg⟩,rfl⟩
  change s.regs.r12 + 1#64 = BitVec.ofNat 64 (j.val+1)
  rw [h.posReg,next_word]

theorem hold (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.rip 56) s)
    (guard : Guard initial s) :
    let t := delayed initial.rip s
    Replay initial.rip (continuation initial) s (delayedTrace initial.rip) t ∧
      Searching l i code initial j.val progress.defer (sitePC initial.rip 57) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨path,ct⟩ := delayed_run o.entry (h.toPinned.cursor o guard)
  have keep := travel_delayed s initial.rip
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,h.posReg,h.totalReg,?_⟩,rfl⟩
  change s.regs.r14 + 1#64 = BitVec.ofNat 64 (progress.held+1)
  rw [h.heldReg,next_word]

theorem send_more (o : Start l i peers d code initial)
    (h : Searching l i code initial j.val progress (sitePC initial.rip 54) s)
    (guard : Guard initial s) :
    let t := launched initial.rip s
    Replay initial.rip (continuation initial) s (launchedTrace initial.rip) t ∧
      Searching l i code initial j.val {progress with pending := progress.pending+1} (sitePC initial.rip 57) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨path,ct⟩ := launched_run o.entry (h.toPinned.cursor o guard) (o.valid 57)
  have keep := travel_launched s initial.rip
  refine ⟨path,⟨keep.pins h.toIndexed ct.pc,h.posReg,?_,h.heldReg⟩,rfl⟩
  change s.regs.rbp + 1#64 = BitVec.ofNat 64 (progress.pending+1)
  rw [h.totalReg,next_word]

end Discv5.LookupAdvance.X86_64
