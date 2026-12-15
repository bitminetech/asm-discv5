import Proofs.Discv5ShellReceiveMacOSX86PushRun
import Proofs.Discv5ShellReceiveMacOSX86ClockPlan

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (spill_one_less spills push_effect read_word_unchanged read_write_word)
open Discv5.ShellReceive.X86_64.Linux (afterPush pushInstruction)
open Discv5.ShellReceive.MacOS.Imports (intelImages)

open Discv5.ShellNow.X86_64.MacOS (Grants Completion Replay Granted Entry Preserved Frame frame)
open Discv5.Bucket.X86_64 (call_effect)

theorem prologue_memory (s : Cpu) : (prologue s).mem = spills s 6 := by
  have mask (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  simp [prologue, savePrefix, saveOrder, Cpu.push, Cpu.getReg, Cpu.writeMem, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, mask, spills, spillAddress, spillRegister,
    BitVec.sub_sub, BitVec.reduceAdd]

def clockChild (s : Cpu) : Cpu := step (instruction LocalCall.now.slot) (prologue s)

structure ClockApart (s : Cpu) (a : Val) : Prop where
  link : WordApart (s.regs.rsp - 272) a
  child : ¬ (frame (s.regs.rsp - 272)).Contains a

structure Unmodified (s : Cpu) (p : Val) : Prop where
  spills : ∀ i < 8, SpillApart s (p + BitVec.ofNat 64 i)
  clock : ∀ i < 8, ClockApart s (p + BitVec.ofNat 64 i)

structure EntryLoans (s : Cpu) (exports : String → Val) : Prop where
  live : s.ms = none
  forward : s.flags.df = false
  image : InitialImage s exports
  outside : ReturnOutside s
  target : canonical (LocalCall.target s.rip .now) = true
  stable : Excludes s (ClockApart s)
  deadline : Unmodified s s.regs.rsi
  socket : Unmodified s s.regs.rdi

theorem prologue_segment {s : Cpu} {exports : String → Val}
    (entry : EntryLoans s exports) :
    ∃ trace, trace.length = 10 ∧ Segment s.rip (continuation s) s trace (prologue s) ∧
      Stable s exports (prologue s).mem ∧ (prologue s).rip = pcAt s.rip LocalCall.now.slot := by
  obtain ⟨trace, k, run⟩ := (prologue_block entry.image entry.live).run entry.outside
  rw [prologue_exec _ entry.live] at run
  exact ⟨trace, k, run, by rw [prologue_memory]; exact entry.image.stable, rfl⟩

theorem clock_link {s : Cpu} {exports : String → Val} (entry : EntryLoans s exports) :
    let child := clockChild s
    child.mem = (spills s 6).writeSize .q (s.regs.rsp - 272) (LocalCall.link s.rip .now) ∧
      child.regs.rsp = s.regs.rsp - 272 ∧ child.regs.rbx = s.regs.rdi ∧
      child.regs.rbp = s.regs.rsi ∧ child.regs.r12 = s.regs.rdx ∧ child.flags.df = false := by
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  have live : (prologue s).ms = none := entry.live
  obtain ⟨_, sp, _, _, memory⟩ := local_call .now s.rip _ pc live entry.target
  have raw := call_effect _ LocalCall.now.displacement live (by rw [pc, local_call_target]; exact entry.target)
  refine ⟨?_, sp.trans (named_clock_frame s), ?_⟩
  · rw [clockChild, memory, named_clock_frame, prologue_memory]
  · rw [clockChild, (local_call_encoded .now).1, raw]
    exact ⟨rfl, rfl, rfl, entry.forward⟩

theorem clock_frame {s t : Cpu} {exports : String → Val} (entry : EntryLoans s exports)
    (frameOK : Frame (clockChild s) t) : Stable s exports t.mem ∧
      ∀ p : Val, Unmodified s p → t.mem.readSize .q p = s.mem.readSize .q p := by
  obtain ⟨mem, stack, _⟩ := clock_link entry
  have same (a : Val) (h : ClockApart s a) : t.mem.read a = (spills s 6).read a := by
    rw [frameOK _ (by rw [stack]; exact h.child), mem]
    exact h.link.read _ _
  exact ⟨entry.image.stable.preserved entry.stable same,
    fun p grant => read_word_unchanged p fun i hi =>
      (same _ (grant.clock i hi)).trans (spills_frame (grant.spills i hi) 6 (by decide))⟩

end Discv5.ShellReceive.MacOS.X86_64
