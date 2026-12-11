import Proofs.Discv5ShellReceiveARM64LinuxDatagram

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def dataAddress (t : State) : State :=
  (t.writeReg64 (.gpr 10) (t.readReg64 (.gpr 21) + 56#64)).advancePC

def padBegin (t : State) : State :=
  ((dataAddress t).writeReg64 (.gpr 10)
    (t.readReg64 (.gpr 21) + 56#64 + t.readReg64 (.gpr 22))).advancePC

def padEntry (t : State) : State :=
  ((padBegin t).writeReg64 (.gpr 11) (t.readReg64 (.gpr 21) + t.readReg64 (.gpr 9))).advancePC

theorem pad_setup {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 68) :
    ∃ trace, Replay s t trace [] (padEntry t) ∧ trace.length = 3 ∧
      (padEntry t).pc = pcAt s.pc 71 := by
  have a : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 21) 56 false) t = dataAddress t :=
    Discv5.Bucket.ARM64.add_imm s.pc t (.gpr 10) (.gpr 21) 56
  have at69 : (dataAddress t).pc = pcAt s.pc 69 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have b : (userProgram s.pc).evalInst
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 0) (dataAddress t) = padBegin t :=
    Discv5.Action.ARM64.add_gpr s.pc (dataAddress t) (.gpr 10) (.gpr 10) (.gpr 22)
  have at70 : (padBegin t).pc = pcAt s.pc 70 := by
    change (dataAddress t).pc + 4#64 = _
    rw [at69]
    exact pc_step (by decide)
  have c : (userProgram s.pc).evalInst
      (.addSubShift .W64 .ADD (.gpr 11) (.gpr 21) (.gpr 9) .LSL 0) (padBegin t) = padEntry t :=
    Discv5.Action.ARM64.add_gpr s.pc (padBegin t) (.gpr 11) (.gpr 21) (.gpr 9)
  have at71 : (padEntry t).pc = pcAt s.pc 71 := by
    change (padBegin t).pc + 4#64 = _
    rw [at70]
    exact pc_step (by decide)
  have r68 := retire e stable (i := 68) position running (by decide +kernel) (by decide) a
  have r69 := retire e (u := dataAddress t) stable at69 running (by decide +kernel) (by decide) b
  have r70 := retire e (u := padBegin t) stable at70 running (by decide +kernel) (by decide) c
  exact ⟨_, (r68.append r69).append r70, rfl, at71⟩

def padCompared (t : State) : State :=
  (t.setPState (Discv5.Model.Closer.ARM64.compareFlags (t.readReg64 (.gpr 10)) (t.readReg64 (.gpr 11)))).advancePC

theorem pad_test {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 71) :
    let done := (t.readReg64 (.gpr 11)).toNat ≤ (t.readReg64 (.gpr 10)).toNat
    let next : Slot := if done then 81 else 73
    ∃ trace, Replay s t trace [] ((padCompared t).setPC (pcAt s.pc next)) ∧
      trace.length = 2 := by
  have step : (userProgram s.pc).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0) t =
      padCompared t := Discv5.Action.ARM64.compare_gpr s.pc t (.gpr 10) (.gpr 11)
  have cmp := retire e stable (i := 71) position running (by decide +kernel) (by decide) step
  have at72 : (padCompared t).pc = pcAt s.pc 72 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have branch : conditionDest (padCompared t) .CS 36 =
      pcAt s.pc (if (t.readReg64 (.gpr 11)).toNat ≤ (t.readReg64 (.gpr 10)).toNat then 81 else 73) := by
    unfold conditionDest
    change (if ConditionHolds .CS (Discv5.Model.Closer.ARM64.compareFlags (t.readReg64 (.gpr 10))
      (t.readReg64 (.gpr 11))) then (padCompared t).pc + (36 : Address) else _) = _
    rw [Discv5.ChallengeFind.ARM64.compare_cs, at72]
    by_cases done : (t.readReg64 (.gpr 11)).toNat ≤ (t.readReg64 (.gpr 10)).toNat
    · rw [if_pos (decide_eq_true_eq.mpr done), if_pos done]
      simp only [pcAt, BitVec.add_assoc]
      rfl
    · rw [if_neg (fun yes => done (decide_eq_true_eq.mp yes)), if_neg done]
      exact pc_step (by decide)
  obtain ⟨trace, jump, len⟩ := conditional e (t := padCompared t) stable running at72 .CS 36 (by decide +kernel) branch
  exact ⟨_, cmp.append jump, by simp only [List.length_append, List.length_cons, List.length_nil, len]⟩

def padWrite (t : State) : State :=
  let addr := t.readReg64 (.gpr 10)
  ((t.setMem (t.mem.write8 addr 0#8)).writeReg64 (.gpr 10) (addr + 1)).advancePC

def padLoop (s t : State) : State := (padWrite t).setPC (pcAt s.pc 71)

theorem pad_store {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 73)
    (off : Nat) (fits : off < eventCapacity)
    (addr : t.readReg64 (.gpr 10) = (eventStorage s).base + BitVec.ofNat 64 off) :
    ∃ trace, Replay s t trace [] (padLoop s t) ∧
      trace.length = 2 ∧ Frame s (padLoop s t) := by
  have writable : t.mem.canWrite (t.readReg64 (.gpr 10)) 1 = true := by
    rw [addr]
    exact write_permission stable (e.writes (eventStorage s) (by simp [writableRegions]))
      (off := off) (width := 1) (by change off + 1 ≤ eventCapacity; omega)
  have effect : (userProgram s.pc).evalInst (.str .B8 .xzr (.PostIndex (.gpr 10) 1)) t = padWrite t := by
    change (if !(t.mem.canWrite (t.readReg64 (.gpr 10)) 1) then _ else _) = _
    rw [writable]
    rfl
  have store := retire e stable (i := 73) position running (by decide +kernel) (by decide) effect (by
    change WriteLoan s t (t.readReg64 (.gpr 10)) 1
    rw [addr]
    exact write_loan e stable (r := eventStorage s) (by simp [writableRegions])
      (by change off + 1 ≤ eventCapacity; omega))
  have owned : ∀ i < [0#8].length, Writable s (t.readReg64 (.gpr 10) + BitVec.ofNat 64 i) := by
    intro i fit
    change i < 1 at fit
    rw [addr]
    exact ⟨eventStorage s, by simp [writableRegions], offset_span
      (e.regions (eventStorage s) (by simp [writableRegions])) (off := off) (width := 1) (by change off + 1 ≤ eventCapacity; omega) i fit⟩
  have after := frame_bytes stable (t.readReg64 (.gpr 10)) [0#8] owned
  have same : (t.setMem (t.mem.writeBytes (t.readReg64 (.gpr 10)) [0#8])).mem = (padWrite t).mem := by
    dsimp only [Memory.writeBytes, padWrite, State.setMem, State.writeReg64, State.advancePC]
  have safe := frame_same_memory same after
  have at74 : (padWrite t).pc = pcAt s.pc 74 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have loop : (userProgram s.pc).evalInst (.b (-12#64)) (padWrite t) = padLoop s t := by
    change (padWrite t).setPC ((padWrite t).pc + (-12#64)) = (padWrite t).setPC (pcAt s.pc 71)
    rw [at74]
    change (padWrite t).setPC (s.pc + 296#64 + (-12#64)) = (padWrite t).setPC (s.pc + 284#64)
    rw [BitVec.add_assoc, show 296#64 + (-12#64) = 284#64 from by decide +kernel]
  have jump := retire e (u := padWrite t) safe at74 running (by decide +kernel) (by decide) loop
  exact ⟨_, store.append jump, rfl, safe⟩

end Discv5.ShellReceive.ARM64.Linux
