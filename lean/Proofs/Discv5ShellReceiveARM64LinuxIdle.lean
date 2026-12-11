import Proofs.Discv5ShellReceiveARM64LinuxEpilogue

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def putEvent (t : State) (off : Address) (src : BitVec 5) : State :=
  (t.setMem (t.mem.write64 (t.readReg64 (.gpr 21) + off) (t.readReg64 (.gpr src)))).advancePC

theorem event_store {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    {i : Slot} (position : t.pc = pcAt s.pc i) (off : Nat) (fits : off + 8 ≤ eventCapacity)
    (src : BitVec 5)
    (encoding : decoded i = some (.str .X64 (.gpr src) (.Offset (.gpr 21) (BitVec.ofNat 64 off)))) :
    Replay s t
      [observe i (.str .X64 (.gpr src) (.Offset (.gpr 21) (BitVec.ofNat 64 off))) t] []
      (putEvent t (BitVec.ofNat 64 off) src) ∧ Frame s (putEvent t (BitVec.ofNat 64 off) src) := by
  have grant : t.mem.canWrite (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off) 8 = true := by
    rw [eventAddr]
    exact write_permission stable (e.writes (eventStorage s) (by simp [writableRegions])) fits
  have store : (userProgram s.pc).evalInst (.str .X64 (.gpr src) (.Offset (.gpr 21) (BitVec.ofNat 64 off))) t =
    putEvent t (BitVec.ofNat 64 off) src :=
    Discv5.Action.ARM64.store_gpr s.pc t src 21 (BitVec.ofNat 64 off) grant
  have written := frame_write stable (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off) (t.readReg64 (.gpr src))
    (fun j fit => ⟨eventStorage s, by simp [writableRegions], by
      rw [eventAddr]
      exact offset_span (e.regions (eventStorage s) (by simp [writableRegions])) fits j fit⟩)
  exact ⟨retire e stable position running encoding (by intro impossible; cases impossible) store (by
      change WriteLoan s t (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off) 8
      rw [eventAddr]
      exact write_loan e stable (r := eventStorage s) (by simp [writableRegions]) fits),
    frame_same_memory (by dsimp only [putEvent, State.setMem, State.advancePC]) written⟩

def normalizedErrno (t : State) : State :=
  (t.writeReg64 (.gpr 9) (-(t.readReg64 .x0))).advancePC

theorem normalize_errno {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 75) :
    Replay s t
      [observe 75 (.addSubShift .W64 .SUB (.gpr 9) .xzr .x0 .LSL 0) t] [] (normalizedErrno t) := by
  have step := Discv5.Action.ARM64.sub_gpr s.pc t (.gpr 9) .xzr .x0
  change (userProgram s.pc).evalInst (.addSubShift .W64 .SUB (.gpr 9) .xzr .x0 .LSL 0) t =
    (t.writeReg64 (.gpr 9) (0#64 - t.readReg64 .x0)).advancePC at step
  rw [BitVec.zero_sub] at step
  exact retire e stable position running (by decide +kernel) (by decide) step

def idleSize (t : State) : State := (t.writeReg64 (.gpr 10) 24).advancePC
def idleSizeStored (t : State) : State := putEvent (idleSize t) 0 10
def idleKind (t : State) : State := ((idleSizeStored t).writeReg64 (.gpr 10) 8).advancePC
def idleKindStored (t : State) : State := putEvent (idleKind t) 8 10
def idlePublished (t : State) : State := putEvent (idleKindStored t) 16 9

theorem publish_idle {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (position : t.pc = pcAt s.pc 76) :
    ∃ trace, Replay s t trace [] (idlePublished t) ∧ trace.length = 5 ∧
      Frame s (idlePublished t) ∧ (idlePublished t).pc = pcAt s.pc 81 := by
  have p77 : (idleSize t).pc = pcAt s.pc 77 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have p78 : (idleSizeStored t).pc = pcAt s.pc 78 := by
    change (idleSize t).pc + 4#64 = _
    rw [p77]
    exact pc_step (by decide)
  have p79 : (idleKind t).pc = pcAt s.pc 79 := by
    change (idleSizeStored t).pc + 4#64 = _
    rw [p78]
    exact pc_step (by decide)
  have p80 : (idleKindStored t).pc = pcAt s.pc 80 := by
    change (idleKind t).pc + 4#64 = _
    rw [p79]
    exact pc_step (by decide)
  have p81 : (idlePublished t).pc = pcAt s.pc 81 := by
    change (idleKindStored t).pc + 4#64 = _
    rw [p80]
    exact pc_step (by decide)
  have r76 := retire e stable (i := 76) position running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 24 0) t = idleSize t from rfl)
  obtain ⟨r77, sizeFrame⟩ := event_store e (t := idleSize t) stable running eventAddr p77 0 (by decide) 10 (by decide +kernel)
  have r78 := retire e (u := idleSizeStored t) sizeFrame p78 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 8 0) (idleSizeStored t) = idleKind t from rfl)
  obtain ⟨r79, kindFrame⟩ := event_store e (t := idleKind t) sizeFrame running eventAddr p79 8 (by decide) 10 (by decide +kernel)
  obtain ⟨r80, fullFrame⟩ := event_store e (t := idleKindStored t) kindFrame running eventAddr p80 16 (by decide) 9 (by decide +kernel)
  exact ⟨_, (((r76.append r77).append r78).append r79).append r80, rfl, fullFrame, p81⟩

end Discv5.ShellReceive.ARM64.Linux
