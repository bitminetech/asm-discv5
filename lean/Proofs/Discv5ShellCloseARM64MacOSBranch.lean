import Proofs.Discv5ShellCloseARM64MacOSPrologue
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC site_succ saved)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)
open Discv5.Model.Closer.ARM64 (add_exact)

set_option maxHeartbeats 1200000

def found (s : State) : Address := s.mem.read64 (context s)

def held (s : State) : State := ((saved s 4).writeReg64 (.gpr 19) (context s)).setPC (sitePC s.pc 6)

def loaded (s : State) : State := ((held s).writeReg64 .x0 (found s)).setPC (sitePC s.pc 7)

def markedFlags (s : State) : State :=
  ((loaded s).setPState (AddWithCarry64 (found s) 1 false).2).setPC (sitePC s.pc 8)

def choiceSite (s : State) : Nat := if found s = closed then 12 else 9

def selected (s : State) : State := (markedFlags s).setPC (sitePC s.pc (choiceSite s))

def atStub (s : State) : State :=
  ((selected s).writeReg64 .lr (resume s.pc)).setPC (stubPC s.pc)

private theorem kept_context {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (p : Address)
    (hit : Within (context s) 8 p) : ¬ Within (frame s).base 80 p := by
  obtain ⟨i, width, eq⟩ := hit
  have member : (Region.mk (context s) 64).Contains p := by
    rw [eq]
    exact offset_in entry.contextValid (by change i < 64; omega)
  intro stack
  exact entry.contextFrameApart p member (frameContains entry stack)

theorem savedSocket {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) :
    (saved s 4).mem.read64 (context s) = found s := by
  apply read64_same
  intro i width
  refine (savedWrites s 4 (by decide)).1 _ ?_
  intro r member
  simp only [List.mem_singleton] at member
  subst r
  exact kept_context entry _ ⟨i, width, rfl⟩

private theorem compareZero (value : Address) :
    (AddWithCarry64 value 1 false).2.z = (value == closed) := by
  change ((evalAddSub .W64 .ADD value 1).1 == 0#64) = (value == closed)
  rw [add_exact]
  by_cases atSentinel : value = closed
  · rw [atSentinel]
    decide
  · have notZero : value + 1#64 ≠ 0#64 := by
      intro zero
      apply atSentinel
      change value = 18446744073709551615#64
      bv_decide
    change (value + 1#64 == 0#64) = (value == closed)
    rw [beq_eq_false_iff_ne.mpr notZero, beq_eq_false_iff_ne.mpr atSentinel]

def branchTrace (s : State) : List Observation :=
  [(observe (saved s 4) instructions[5]!),
   (observe (held s) instructions[6]!),
   (observe (loaded s) instructions[7]!),
   (observe (markedFlags s) instructions[8]!)]

theorem selectDescriptor {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (saved s 4) (branchTrace s) (selected s) := by
  have writes := savedWrites s 4 (by decide)
  have first := executeMain (regs := regs) (c := c) (u := saved s 4) entry writes ⟨5,by decide⟩
    rfl entry.running
    (show (program s.pc).evalInst instructions[5]! (saved s 4) = held s from by
      have moved : (program s.pc).evalInst instructions[5]! (saved s 4) =
          ((saved s 4).writeReg64 (.gpr 19) (context s)).advancePC :=
        Discv5.Action.ARM64.move_gpr s.pc (saved s 4) (.gpr 19) .x0
      rw [moved]
      change ((saved s 4).writeReg64 (.gpr 19) (context s)).setPC (sitePC s.pc 5 + 4#64) = _
      rw [site_succ]
      rfl)
  have readPermission : (held s).mem.canRead ((held s).readReg64 (.gpr 19) + 0#64) 8 = true := by
    change (saved s 4).mem.canRead (context s + 0#64) 8 = true
    rw [BitVec.add_zero]
    exact writes.2.2 _ _ entry.socketRead
  have second := executeMain (regs := regs) (c := c) (u := held s) entry writes ⟨6,by decide⟩
    rfl entry.running
    (show (program s.pc).evalInst instructions[6]! (held s) = loaded s from by
      have effect : (program s.pc).evalInst instructions[6]! (held s) =
          ((held s).writeReg64 .x0 ((held s).mem.read64 ((held s).readReg64 (.gpr 19) + 0#64))).advancePC :=
        Discv5.Action.ARM64.load_gpr s.pc _ 0 19 0 readPermission
      rw [effect, show (held s).readReg64 (.gpr 19) + 0#64 = context s from BitVec.add_zero _]
      change ((held s).writeReg64 .x0 ((saved s 4).mem.read64 (context s))).setPC (sitePC s.pc 6 + 4#64) = _
      rw [savedSocket entry, site_succ]
      rfl)
  have third := executeMain (regs := regs) (c := c) (u := loaded s) entry writes ⟨7,by decide⟩
    rfl entry.running
    (show (program s.pc).evalInst instructions[7]! (loaded s) = markedFlags s from by
      change ((loaded s).setPState (AddWithCarry64 (found s) 1 false).2).setPC (sitePC s.pc 7 + 4#64) = _
      rw [site_succ]
      rfl)
  have fourth := executeMain (regs := regs) (c := c) (u := markedFlags s) entry writes ⟨8,by decide⟩
    rfl entry.running
    (show (program s.pc).evalInst instructions[8]! (markedFlags s) = selected s from by
      change (if (AddWithCarry64 (found s) 1 false).2.z then
        (markedFlags s).setPC (sitePC s.pc 8 + 16#64) else
        (markedFlags s).setPC (sitePC s.pc 8 + 4#64)) = _
      rw [compareZero]
      unfold selected choiceSite
      by_cases sentinel : found s = closed
      · simp only [sentinel, beq_self_eq_true, if_true]
        rw [show sitePC s.pc 8 + 16#64 = sitePC s.pc 12 from BitVec.add_assoc _ _ _]
      · simp only [sentinel, beq_eq_false_iff_ne.mpr sentinel, Bool.false_eq_true, if_false, site_succ])
  exact first.append (second.append (third.append fourth))

theorem enterStub {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s)
    (liveSocket : found s ≠ closed) :
    Prefix s.pc (continuation s) loader regs c (selected s) [observe (selected s) instructions[9]!] (atStub s) := by
  have atSite : (selected s).pc = sitePC s.pc 9 := by simp [selected, choiceSite, liveSocket, State.setPC]
  apply executeMain (u := selected s) entry (savedWrites s 4 (by decide)) ⟨9,by decide⟩ atSite entry.running
  change ((selected s).writeReg64 .lr ((selected s).pc + 4#64)).setPC ((selected s).pc + callDelta) = _
  rw [atSite, site_succ]
  rfl

end Discv5.ShellClose.ARM64.MacOS
