import Proofs.Discv5ShellClockARM64WindowsRandomSetup
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def rngCall (base : Address) (u : State) : State :=
  Discv5.Model.NodeCount.ARM64.writeAt u 30 (sitePC base 15) (importPC base)

theorem call_import {clockAPI rngAPI : Address} {s u : State} (c : RandomCompletion)
    (entry : Entry clockAPI rngAPI s) (loaded : Loaded words s.pc u.mem)
    (live : u.status = .Running) (atCall : u.pc = sitePC s.pc 14) :
    Replay s.pc (continuation s) rngAPI (destination s) c u [⟨sitePC s.pc 14, none, none, none⟩] (rngCall s.pc u) := by
  have step : (program s.pc).evalInst instructions[14]! u = rngCall s.pc u := by
    change Discv5.Model.NodeCount.ARM64.writeAt u 30 (u.pc + 4#64) (u.pc + 0xdb4#64) = _
    rw [atCall, site_advance]
    rfl
  have result := retire c entry ⟨14, by decide⟩ loaded live atCall step
  change Replay s.pc (continuation s) rngAPI (destination s) c u [⟨u.pc, none, none, none⟩] _ at result
  rwa [atCall] at result

def rngPage (base : Address) : Address := (importPC base &&& 0xfffffffffffff000#64) + 0x1000#64
def pageLoaded (base : Address) (u : State) : State := (u.writeReg64 (.gpr 16) (rngPage base)).advancePC
def addressLoaded (base api : Address) (u : State) : State := ((pageLoaded base u).writeReg64 (.gpr 16) api).advancePC
def importedCall (base api : Address) (u : State) : State := (addressLoaded base api u).setPC api

def importTrace (base api : Address) (c : RandomCompletion) (u : State) : List Observation :=
  [⟨sitePC (importPC base) 0, none, none, none⟩,
   ⟨sitePC (importPC base) 1, some (slot base, 8), none, none⟩,
   ⟨sitePC (importPC base) 2, none, none, none⟩, rngEvent c (importedCall base api u)]

theorem execute_import {clockAPI rngAPI : Address} {s u : State} (c : RandomCompletion)
    (entry : Entry clockAPI rngAPI s) (loaded : Loaded importWords (importPC s.pc) u.mem)
    (readable : u.mem.canRead (slot s.pc) 8 = true) (binding : u.mem.read64 (slot s.pc) = rngAPI)
    (live : u.status = .Running) (start : u.pc = importPC s.pc)
    (ret : u.readReg64 .lr = sitePC s.pc 15) (args : CallPermitted u (destination s)) :
    Replay s.pc (continuation s) rngAPI (destination s) c u (importTrace s.pc rngAPI c u)
      (c.state (importedCall s.pc rngAPI u)) := by
  have p0 : u.pc = sitePC (importPC s.pc) 0 := by simpa [sitePC] using start
  have p1 : (pageLoaded s.pc u).pc = sitePC (importPC s.pc) 1 := by
    change u.pc + 4#64 = _
    rw [start]
    rfl
  have p2 : (addressLoaded s.pc rngAPI u).pc = sitePC (importPC s.pc) 2 := by
    change u.pc + 4#64 + 4#64 = _
    rw [start, BitVec.add_assoc]
    rfl
  have page : (Program.ofWords (importPC s.pc) importWords [] noSyscalls).evalInst importInstructions[0]! u = pageLoaded s.pc u := by
    change (u.writeReg64 (.gpr 16) ((u.pc &&& 0xfffffffffffff000#64) + 0x1000#64)).advancePC = _
    rw [start]
    rfl
  have pointer : (Program.ofWords (importPC s.pc) importWords [] noSyscalls).evalInst importInstructions[1]! (pageLoaded s.pc u) = addressLoaded s.pc rngAPI u := by
    change (Program.ofWords (importPC s.pc) importWords [] noSyscalls).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (0xb58#64))) (pageLoaded s.pc u) = _
    have grant : (pageLoaded s.pc u).mem.canRead ((pageLoaded s.pc u).readReg64 (.gpr 16) + 0xb58#64) 8 = true := readable
    have effect := Discv5.IPLAN.ARM64.ldr64_effect (importPC s.pc) (pageLoaded s.pc u) 16 16 (0xb58#64) grant
    change (Discv5.IPLAN.ARM64.program (importPC s.pc)).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (0xb58#64))) (pageLoaded s.pc u) = _
    rw [effect]
    change ((pageLoaded s.pc u).writeReg64 (.gpr 16) (u.mem.read64 (slot s.pc))).advancePC = _
    rw [binding]
    rfl
  have jump : (Program.ofWords (importPC s.pc) importWords [] noSyscalls).evalInst importInstructions[2]! (addressLoaded s.pc rngAPI u) = importedCall s.pc rngAPI u := rfl
  have h0 := retire_import c entry ⟨0, by decide⟩ loaded live p0 page
  have h1 := retire_import (current := pageLoaded s.pc u) (next := addressLoaded s.pc rngAPI u) c entry ⟨1, by decide⟩ loaded live p1 pointer
  have h2 := retire_import (current := addressLoaded s.pc rngAPI u) (next := importedCall s.pc rngAPI u) c entry ⟨2, by decide⟩ loaded live p2 jump
  change Replay s.pc (continuation s) rngAPI (destination s) c u [⟨u.pc, none, none, none⟩] _ at h0
  change Replay s.pc (continuation s) rngAPI (destination s) c (pageLoaded s.pc u) [⟨(pageLoaded s.pc u).pc, some (slot s.pc, 8), none, none⟩] _ at h1
  change Replay s.pc (continuation s) rngAPI (destination s) c (addressLoaded s.pc rngAPI u) [⟨(addressLoaded s.pc rngAPI u).pc, none, none, none⟩] _ at h2
  rw [p0] at h0
  rw [p1] at h1
  rw [p2] at h2
  have allowed : CallPermitted (importedCall s.pc rngAPI u) (destination s) := args
  have call : Replay s.pc (continuation s) rngAPI (destination s) c (importedCall s.pc rngAPI u)
      [rngEvent c (importedCall s.pc rngAPI u)] (c.state (importedCall s.pc rngAPI u)) :=
    .boundary live (Ne.symm entry.returnOutside.2.2.2) rfl ret allowed (.done _)
  exact h0.append (h1.append (h2.append call))
end Discv5.ShellClock.ARM64.Windows
