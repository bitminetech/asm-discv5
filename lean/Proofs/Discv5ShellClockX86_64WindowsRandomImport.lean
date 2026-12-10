import Proofs.Discv5ShellClockX86_64WindowsRandomCall

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset readN_congr)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def Protected (s t : Cpu) : Prop :=
  ∀ a, ¬(frame s.regs.rsp).Contains a → ¬(childFrame s.regs.rsp).Contains a →
    t.mem.read a = s.mem.read a

theorem called_protected {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) (hprot : Protected s t)
    {a : Val} (outsideFrame : ¬(frame s.regs.rsp).Contains a)
    (outsideChild : ¬(childFrame s.regs.rsp).Contains a) (outsideTick : ¬(tick s).Contains a) :
    (called s t).mem.read a = s.mem.read a := by
  rw [called_memory entry live stack outsideFrame outsideTick, hprot a outsideFrame outsideChild]

theorem called_import {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) (hprot : Protected s t) :
    fetched (called s t) importImage.length = importImage := by
  apply List.ext_getElem
  · simp [fetched]
  · intro i hi _
    have fit : i < importImage.length := by simpa [fetched] using hi
    have inCode := region_offset _ (entry.valid (rngThunk s.rip) (by simp)) i fit
    have apart (r : Region) (hr : r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s]) :
        ¬ r.Contains ((rngThunk s.rip).base + BitVec.ofNat 64 i) :=
      (entry.stable r hr (rngThunk s.rip) (by simp)) _ inCode
    simp only [fetched, List.getElem_map, List.getElem_range]
    change UInt8.ofNat ((called s t).mem.read ((rngThunk s.rip).base + BitVec.ofNat 64 i)).toNat = _
    rw [called_protected entry live stack hprot (apart _ (by simp)) (apart _ (by simp)) (apart _ (by simp)),
      entry.rngImport i fit, getElem!_pos importImage i fit]
    exact UInt8.ofNat_toNat ..

theorem called_slot {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) (hprot : Protected s t) :
    (called s t).mem.readSize .q (rngSlot s.rip).base = rngAPI := by
  rw [← entry.rngValue]
  change (called s t).mem.readN (rngSlot s.rip).base 8 = s.mem.readN (rngSlot s.rip).base 8
  apply readN_congr
  intro i hi
  have inSlot := region_offset _ (entry.valid (rngSlot s.rip) (by simp)) i hi
  have apart (r : Region) (hr : r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s]) :
      ¬ r.Contains ((rngSlot s.rip).base + BitVec.ofNat 64 i) :=
    (entry.stable r hr (rngSlot s.rip) (by simp)) _ inSlot
  exact called_protected entry live stack hprot (apart _ (by simp)) (apart _ (by simp)) (apart _ (by simp))

theorem import_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.rip + 6 + 5330)) = true) :
    step importInstruction s = s.setRip (s.mem.readSize .q (s.rip + 6 + 5330)) := by
  simp [importInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Cpu.setRipChecked]
  split <;> simp_all [Cpu.setRip]

def ready (api : Val) (s t : Cpu) : Cpu := (called s t).setRip api

theorem import_step {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) (hprot : Protected s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (called s t)
      [observe (called s t) importInstruction] (ready rngAPI s t) := by
  have active : (called s t).ms = none := by
    simp [called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip, Cpu.push, live]
  have pc : (called s t).rip = (rngThunk s.rip).base := rfl
  have running : (called s t).rip ≠ continuation s := by
    intro eq
    have inside : (rngThunk s.rip).Contains (called s t).rip := by
      rw [pc]
      have h := region_offset _ (entry.valid (rngThunk s.rip) (by simp)) 0 (by change 0 < 6; decide)
      simpa using h
    exact (entry.returnOutside (rngThunk s.rip) (by simp)) (eq ▸ inside)
  have outside : (called s t).rip ≠ rngAPI := by
    intro eq
    have inside : (rngThunk s.rip).Contains (called s t).rip := by
      rw [pc]
      have h := region_offset _ (entry.valid (rngThunk s.rip) (by simp)) 0 (by change 0 < 6; decide)
      simpa using h
    exact (entry.apiOutside rngAPI (by simp) (rngThunk s.rip) (by simp)) (eq ▸ inside)
  have target : (called s t).mem.readSize .q ((called s t).rip + 6 + 5330) = rngAPI := by
    have addr : (rngThunk s.rip).base + 6 + 5330 = (rngSlot s.rip).base := by
      simp [rngThunk, rngSlot, BitVec.add_assoc]
    rw [pc, addr]
    exact called_slot entry live stack hprot
  have effect : step importInstruction (called s t) = ready rngAPI s t := by
    rw [import_effect _ active (by rw [target]; exact entry.rngExecutable.1), target]
    rfl
  exact .loader active running outside pc (called_import entry live stack hprot) effect (.done _)

theorem random_step {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none) :
    Replay random rngAPI s.rip (continuation s) (output s) (ready rngAPI s t)
      [randomEvent random (ready rngAPI s t)] (random.finish (ready rngAPI s t)) := by
  have active : (ready rngAPI s t).ms = none := by
    simp [ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip, Cpu.push, live]
  have permitted : CallPermitted (ready rngAPI s t) (output s) := by
    simpa [ready, Cpu.setRip, CallPermitted] using called_permitted s t live
  refine .system active ?_ rfl permitted (.done _)
  change rngAPI ≠ continuation s
  exact Ne.symm entry.returnNotAPI.2

end Discv5.ShellClock.X86_64.Windows
