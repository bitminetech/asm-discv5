import Proofs.Discv5ShellNowARM64SystemReplay
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline

def pageLoaded (target : Target) (s u : State) : State :=
  (u.writeReg64 (.gpr 16) (slotPage target s.pc)).advancePC

def addressLoaded (target : Target) (api : Address) (s u : State) : State :=
  ((pageLoaded target s u).writeReg64 (.gpr 16) api).advancePC

def importedCall (target : Target) (api : Address) (s u : State) : State :=
  (addressLoaded target api s u).setPC api

def importTrace (target : Target) (api : Address) (base : Address) (outputPtr : Address := 0) : List Observation :=
  let stub := importPC target base
  [⟨sitePC stub 0, none, none, none⟩, ⟨sitePC stub 1, some (slot target base,8), none, none⟩,
    ⟨sitePC stub 2, none, none, none⟩, ⟨api, none, boundaryWrite target outputPtr, some (clockCall target)⟩]

theorem execute_import {target : Target} {api : Address} {s u : State} (c : Completion)
    (entry : Entry target api s) (frame : Frame s u.mem target) (live : u.status = .Running)
    (start : u.pc = importPC target s.pc) (ret : u.readReg64 .lr = resume target s.pc)
    (args : CallPermitted target u) :
    Segment target s.pc api (continuation s) c u (importTrace target api s.pc (u.readReg64 .x0))
      (c.stateFor target (importedCall target api s u)) := by
  have i0 : 0 < (importWords target).length := by cases target <;> decide +kernel
  have i1 : 1 < (importWords target).length := by cases target <;> decide +kernel
  have i2 : 2 < (importWords target).length := by cases target <;> decide +kernel
  have p0 : u.pc = sitePC (importPC target s.pc) 0 := by simpa [sitePC] using start
  have p1 : (pageLoaded target s u).pc = sitePC (importPC target s.pc) 1 := by
    change u.pc + 4#64 = _
    rw [start]
    rfl
  have p2 : (addressLoaded target api s u).pc = sitePC (importPC target s.pc) 2 := by
    change u.pc + 4#64 + 4#64 = _
    rw [start, BitVec.add_assoc]
    rfl
  have page : (program target s.pc).evalInst (importInstructions target)[0]! u = pageLoaded target s u := by
    change (u.writeReg64 (.gpr 16) ((u.pc &&& 0xfffffffffffff000#64) + slotPageDelta target)).advancePC = _
    rw [start]
    rfl
  have readable := slot_same entry frame
  have pointer : (program target s.pc).evalInst (importInstructions target)[1]! (pageLoaded target s u) =
      addressLoaded target api s u := by
    change (program target s.pc).evalInst (.ldr .W64 .X64 false (.gpr 16)
      (.Offset (.gpr 16) (slotInPage target))) (pageLoaded target s u) = _
    have memoryGrant : (pageLoaded target s u).mem.canRead
        ((pageLoaded target s u).readReg64 (.gpr 16) + slotInPage target) 8 = true := readable.1
    have effect : (program target s.pc).evalInst (.ldr .W64 .X64 false (.gpr 16)
        (.Offset (.gpr 16) (slotInPage target))) (pageLoaded target s u) =
          ((pageLoaded target s u).writeReg64 (.gpr 16) (u.mem.read64 (slot target s.pc))).advancePC :=
      Discv5.IPLAN.ARM64.ldr64_effect s.pc (pageLoaded target s u) 16 16 (slotInPage target) memoryGrant
    rw [effect, readable.2]
    rfl
  have jump : (program target s.pc).evalInst (importInstructions target)[2]! (addressLoaded target api s u) =
      importedCall target api s u := rfl
  have step0 := thunk_step (c := c) entry ⟨0,i0⟩ p0 live frame page
  have step1 := thunk_step (c := c) entry ⟨1,i1⟩ p1 live frame pointer
  have step2 := thunk_step (c := c) entry ⟨2,i2⟩ p2 live frame jump
  change Segment target s.pc api (continuation s) c u [⟨u.pc, none, none, none⟩]
    (pageLoaded target s u) at step0
  change Segment target s.pc api (continuation s) c (pageLoaded target s u)
    [⟨(pageLoaded target s u).pc, some (slot target s.pc,8), none, none⟩] (addressLoaded target api s u) at step1
  change Segment target s.pc api (continuation s) c (addressLoaded target api s u)
    [⟨(addressLoaded target api s u).pc, none, none, none⟩] (importedCall target api s u) at step2
  rw [p0] at step0
  rw [p1] at step1
  rw [p2] at step2
  have allowed : CallPermitted target (importedCall target api s u) := by cases target <;> exact args
  have call : Segment target s.pc api (continuation s) c (importedCall target api s u)
      [⟨api, none, boundaryWrite target (u.readReg64 .x0), some (clockCall target)⟩] (c.stateFor target (importedCall target api s u)) :=
    .boundary live (Ne.symm entry.continuationOutside.2.2) rfl allowed ret (.empty _)
  exact step0.append (step1.append (step2.append call))

end Discv5.ShellNow.ARM64.System
