import Proofs.Discv5ShellClockARM64WindowsStatus
import Proofs.Discv5ActionARM64Scalar

set_option linter.unusedVariables false

namespace Discv5.ShellClock.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.Bucket.ARM64 (loadPair load_offset)

def statusOut (s : State) : State := (s.writeReg64 .x0 (s.readReg64 (.gpr 20))).advancePC
def restore23 (s : State) : State := (loadPair (statusOut s) (s.sp + 48#64) (.gpr 23) (.gpr 24)).advancePC
def restore21 (s : State) : State := (loadPair (restore23 s) (s.sp + 32#64) (.gpr 21) (.gpr 22)).advancePC
def restore19 (s : State) : State := (loadPair (restore21 s) (s.sp + 16#64) (.gpr 19) (.gpr 20)).advancePC
def restoreLink (s : State) : State :=
  (loadPair ((restore19 s).writeReg64 .sp (s.sp + 64#64)) s.sp (.gpr 29) .lr).advancePC
def returnState (s : State) : State := (restoreLink s).setPC ((restoreLink s).readReg64 .lr)

private theorem load_last64 (base : Address) (reply : RandomCompletion) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead s.sp 8 = true)
    (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 64)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem status_effect (base : Address) (reply : RandomCompletion) (s : State) :
    (program base).evalInst instructions[17]! s = statusOut s := by
  change (Discv5.Action.ARM64.program base).evalInst
    (.logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0) s = _
  rw [Discv5.Action.ARM64.move_gpr]
  rfl

theorem restore23_effect (base : Address) (reply : RandomCompletion) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 48#64) 8 = true)
    (right : s.mem.canRead (s.sp + 48#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[18]! (statusOut s) = restore23 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48#64)) (statusOut s) = _
  exact load_offset base (statusOut s) 48#64 (.gpr 23) (.gpr 24) aligned left right

theorem restore21_effect (base : Address) (reply : RandomCompletion) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 32#64) 8 = true)
    (right : s.mem.canRead (s.sp + 32#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[19]! (restore23 s) = restore21 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32#64)) (restore23 s) = _
  exact load_offset base (restore23 s) 32#64 (.gpr 21) (.gpr 22) aligned left right

theorem restore19_effect (base : Address) (reply : RandomCompletion) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 16#64) 8 = true)
    (right : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[20]! (restore21 s) = restore19 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16#64)) (restore21 s) = _
  exact load_offset base (restore21 s) 16#64 (.gpr 19) (.gpr 20) aligned left right

theorem restoreLink_effect (base : Address) (reply : RandomCompletion) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead s.sp 8 = true)
    (right : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[21]! (restore19 s) = restoreLink s := by
  exact load_last64 base reply (restore19 s) aligned left right

theorem return_effect (base : Address) (reply : RandomCompletion) (s : State) :
    (program base).evalInst instructions[22]! (restoreLink s) = returnState s := by rfl

theorem epilogue {clockAPI rngAPI : Address} {initial current : State} (entry : Entry clockAPI rngAPI initial) (reply : RandomCompletion)
    (image : Loaded words initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 17) (aligned : current.spAligned = true)
    (readable : ∀ off, off ∈ [0, 8, 16, 24, 32, 40, 48, 56] →
      current.mem.canRead (current.sp + BitVec.ofNat 64 off) 8 = true) :
    Replay initial.pc (continuation initial) rngAPI (destination initial) reply current
      [⟨sitePC initial.pc 17, none, none, none⟩,
       ⟨sitePC initial.pc 18, some (current.sp + 48, 16), none, none⟩,
       ⟨sitePC initial.pc 19, some (current.sp + 32, 16), none, none⟩,
       ⟨sitePC initial.pc 20, some (current.sp + 16, 16), none, none⟩,
       ⟨sitePC initial.pc 21, some (current.sp, 16), none, none⟩,
       ⟨sitePC initial.pc 22, none, none, none⟩] (returnState current) := by
  have p19 : (statusOut current).pc = sitePC initial.pc 18 := by
    change current.pc + 4#64 = _; rw [pc, site_advance]
  have p20 : (restore23 current).pc = sitePC initial.pc 19 := by
    change (statusOut current).pc + 4#64 = _; rw [p19, site_advance]
  have p21 : (restore21 current).pc = sitePC initial.pc 20 := by
    change (restore23 current).pc + 4#64 = _; rw [p20, site_advance]
  have p22 : (restore19 current).pc = sitePC initial.pc 21 := by
    change (restore21 current).pc + 4#64 = _; rw [p21, site_advance]
  have p23 : (restoreLink current).pc = sitePC initial.pc 22 := by
    change (restore19 current).pc + 4#64 = _; rw [p22, site_advance]
  have r0 : current.mem.canRead current.sp 8 = true := by simpa using readable 0 (by simp)
  have r8 : current.mem.canRead (current.sp + 8#64) 8 = true := by simpa using readable 8 (by simp)
  have r16 : current.mem.canRead (current.sp + 16#64) 8 = true := by simpa using readable 16 (by simp)
  have r24 : current.mem.canRead (current.sp + 16#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 24 (by simp)
  have r32 : current.mem.canRead (current.sp + 32#64) 8 = true := by simpa using readable 32 (by simp)
  have r40 : current.mem.canRead (current.sp + 32#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 40 (by simp)
  have r48 : current.mem.canRead (current.sp + 48#64) 8 = true := by simpa using readable 48 (by simp)
  have r56 : current.mem.canRead (current.sp + 48#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 56 (by simp)
  have h18 := retire reply entry ⟨17, by decide⟩ image running pc (status_effect initial.pc reply current)
  have image19 : Loaded words initial.pc (statusOut current).mem := image
  have live19 : (statusOut current).status = .Running := running
  have h19 := retire reply entry ⟨18, by decide⟩ image19 live19 p19 (restore23_effect initial.pc reply current aligned r48 r56)
  have image20 : Loaded words initial.pc (restore23 current).mem := image
  have live20 : (restore23 current).status = .Running := running
  have h20 := retire reply entry ⟨19, by decide⟩ image20 live20 p20 (restore21_effect initial.pc reply current aligned r32 r40)
  have image21 : Loaded words initial.pc (restore21 current).mem := image
  have live21 : (restore21 current).status = .Running := running
  have h21 := retire reply entry ⟨20, by decide⟩ image21 live21 p21 (restore19_effect initial.pc reply current aligned r16 r24)
  have image22 : Loaded words initial.pc (restore19 current).mem := image
  have live22 : (restore19 current).status = .Running := running
  have h22 := retire reply entry ⟨21, by decide⟩ image22 live22 p22 (restoreLink_effect initial.pc reply current aligned r0 r8)
  have image23 : Loaded words initial.pc (restoreLink current).mem := image
  have live23 : (restoreLink current).status = .Running := running
  have h23 := retire reply entry ⟨22, by decide⟩ image23 live23 p23 (return_effect initial.pc reply current)
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply current [⟨current.pc, none, none, none⟩] _ at h18
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (statusOut current) [⟨(statusOut current).pc, some (current.sp + 48, 16), none, none⟩] _ at h19
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (restore23 current) [⟨(restore23 current).pc, some (current.sp + 32, 16), none, none⟩] _ at h20
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (restore21 current) [⟨(restore21 current).pc, some (current.sp + 16, 16), none, none⟩] _ at h21
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (restore19 current) [⟨(restore19 current).pc, some (current.sp, 16), none, none⟩] _ at h22
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (restoreLink current) [⟨(restoreLink current).pc, none, none, none⟩] _ at h23
  rw [pc] at h18
  rw [p19] at h19
  rw [p20] at h20
  rw [p21] at h21
  rw [p22] at h22
  rw [p23] at h23
  exact h18.append (h19.append (h20.append (h21.append (h22.append h23))))

end Discv5.ShellClock.ARM64.Windows
