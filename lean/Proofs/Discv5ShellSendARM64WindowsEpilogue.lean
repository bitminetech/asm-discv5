import Proofs.Discv5ShellSendARM64WindowsStatus

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)
open Discv5.Bucket.ARM64 (loadPair load_offset)

def restore23 (s : State) : State := (loadPair s (s.sp + 48#64) (.gpr 23) (.gpr 24)).advancePC
def restore21 (s : State) : State := (loadPair (restore23 s) (s.sp + 32#64) (.gpr 21) (.gpr 22)).advancePC
def restore19 (s : State) : State := (loadPair (restore21 s) (s.sp + 16#64) (.gpr 19) (.gpr 20)).advancePC
def restoreLink (s : State) : State :=
  (loadPair ((restore19 s).writeReg64 .sp (s.sp + 64#64)) s.sp (.gpr 29) .lr).advancePC
def returnState (s : State) : State := (restoreLink s).setPC ((restoreLink s).readReg64 .lr)

private theorem load_last_pair (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead s.sp 8 = true)
    (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 64)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem restore23_effect (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 48#64) 8 = true)
    (right : s.mem.canRead (s.sp + 48#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[38]! s = restore23 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48#64)) s = _
  exact load_offset base s 48#64 (.gpr 23) (.gpr 24) aligned left right

theorem restore21_effect (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 32#64) 8 = true)
    (right : s.mem.canRead (s.sp + 32#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[39]! (restore23 s) = restore21 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32#64)) (restore23 s) = _
  exact load_offset base (restore23 s) 32#64 (.gpr 21) (.gpr 22) aligned left right

theorem restore19_effect (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + 16#64) 8 = true)
    (right : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[40]! (restore21 s) = restore19 s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16#64)) (restore21 s) = _
  exact load_offset base (restore21 s) 16#64 (.gpr 19) (.gpr 20) aligned left right

theorem restoreLink_effect (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead s.sp 8 = true)
    (right : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[41]! (restore19 s) = restoreLink s := by
  exact load_last_pair base (restore19 s) aligned left right

theorem return_effect (base : Address) (s : State) :
    (program base).evalInst instructions[42]! (restoreLink s) = returnState s := by rfl

theorem epilogue {sendAPI errorAPI table socket act initial current} (entry : Entry sendAPI errorAPI table socket act initial) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame initial current) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 38) (aligned : current.spAligned = true)
    (readable : ∀ off, off ∈ [0, 8, 16, 24, 32, 40, 48, 56] →
      current.mem.canRead (current.sp + BitVec.ofNat 64 off) 8 = true) :
    Replay env initial.pc (continuation initial) sendAPI errorAPI phase current
      [.ordinary ⟨sitePC initial.pc 38, some (current.sp + 48, 16), none⟩,
       .ordinary ⟨sitePC initial.pc 39, some (current.sp + 32, 16), none⟩,
       .ordinary ⟨sitePC initial.pc 40, some (current.sp + 16, 16), none⟩,
       .ordinary ⟨sitePC initial.pc 41, some (current.sp, 16), none⟩,
       .ordinary ⟨sitePC initial.pc 42, none, none⟩] [] phase (returnState current) := by
  have p20 : (restore23 current).pc = sitePC initial.pc 39 := by
    change current.pc + 4#64 = _
    exact (congrArg (· + 4#64) pc).trans (site_advance _ _)
  have p21 : (restore21 current).pc = sitePC initial.pc 40 := by
    change (restore23 current).pc + 4#64 = _
    exact (congrArg (· + 4#64) p20).trans (site_advance _ _)
  have p22 : (restore19 current).pc = sitePC initial.pc 41 := by
    change (restore21 current).pc + 4#64 = _
    exact (congrArg (· + 4#64) p21).trans (site_advance _ _)
  have p23 : (restoreLink current).pc = sitePC initial.pc 42 := by
    change (restore19 current).pc + 4#64 = _
    exact (congrArg (· + 4#64) p22).trans (site_advance _ _)
  have r0 : current.mem.canRead current.sp 8 = true := by simpa using readable 0 (by simp)
  have r8 : current.mem.canRead (current.sp + 8#64) 8 = true := by simpa using readable 8 (by simp)
  have r16 : current.mem.canRead (current.sp + 16#64) 8 = true := by simpa using readable 16 (by simp)
  have r24 : current.mem.canRead (current.sp + 16#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 24 (by simp)
  have r32 : current.mem.canRead (current.sp + 32#64) 8 = true := by simpa using readable 32 (by simp)
  have r40 : current.mem.canRead (current.sp + 32#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 40 (by simp)
  have r48 : current.mem.canRead (current.sp + 48#64) 8 = true := by simpa using readable 48 (by simp)
  have r56 : current.mem.canRead (current.sp + 48#64 + 8#64) 8 = true := by simpa [BitVec.add_assoc] using readable 56 (by simp)
  have h19 := retire entry env phase (u := current) ⟨38, by decide⟩ stable running pc (restore23_effect initial.pc current aligned r48 r56)
  have live20 : (restore23 current).status = .Running := running
  have h20 := retire entry env phase (u := (restore23 current)) ⟨39, by decide⟩ stable live20 p20 (restore21_effect initial.pc current aligned r32 r40)
  have live21 : (restore21 current).status = .Running := running
  have h21 := retire entry env phase (u := (restore21 current)) ⟨40, by decide⟩ stable live21 p21 (restore19_effect initial.pc current aligned r16 r24)
  have live22 : (restore19 current).status = .Running := running
  have h22 := retire entry env phase (u := (restore19 current)) ⟨41, by decide⟩ stable live22 p22 (restoreLink_effect initial.pc current aligned r0 r8)
  have live23 : (restoreLink current).status = .Running := running
  have h23 := retire entry env phase (u := (restoreLink current)) ⟨42, by decide⟩ stable live23 p23 (return_effect initial.pc current)
  change Replay env initial.pc (continuation initial) sendAPI errorAPI phase current [.ordinary ⟨current.pc, some (current.sp + 48, 16), none⟩] [] phase _ at h19
  change Replay env initial.pc (continuation initial) sendAPI errorAPI phase (restore23 current) [.ordinary ⟨(restore23 current).pc, some (current.sp + 32, 16), none⟩] [] phase _ at h20
  change Replay env initial.pc (continuation initial) sendAPI errorAPI phase (restore21 current) [.ordinary ⟨(restore21 current).pc, some (current.sp + 16, 16), none⟩] [] phase _ at h21
  change Replay env initial.pc (continuation initial) sendAPI errorAPI phase (restore19 current) [.ordinary ⟨(restore19 current).pc, some (current.sp, 16), none⟩] [] phase _ at h22
  change Replay env initial.pc (continuation initial) sendAPI errorAPI phase (restoreLink current) [.ordinary ⟨(restoreLink current).pc, none, none⟩] [] phase _ at h23
  rw [pc] at h19
  rw [p20] at h20
  rw [p21] at h21
  rw [p22] at h22
  rw [p23] at h23
  exact h19.append (h20.append (h21.append (h22.append h23)))

def outputStatus (u : State) : State := (u.writeReg64 .x0 0).advancePC

def releaseLocal (u : State) : State :=
  ((outputStatus u).writeReg64 .sp (u.sp + 128#64)).advancePC

theorem release {sendAPI errorAPI table socket act s u}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame s u) (live : u.status = .Running) (pc : u.pc = sitePC s.pc 36) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase u
      [.ordinary ⟨sitePC s.pc 36, none, none⟩, .ordinary ⟨sitePC s.pc 37, none, none⟩]
      [] phase (releaseLocal u) := by
  have moved := retire entry env phase ⟨36, by decide⟩ stable live pc
    (show (program s.pc).evalInst instructions[36]! u = outputStatus u from rfl)
  have next : (outputStatus u).pc = sitePC s.pc 37 :=
    (congrArg (· + 4#64) pc).trans (site_advance _ _)
  have released := retire (u := outputStatus u) entry env phase ⟨37, by decide⟩ stable live next
    (show (program s.pc).evalInst instructions[37]! (outputStatus u) = releaseLocal u from
      Discv5.Bucket.ARM64.add_imm s.pc (outputStatus u) .sp .sp 128)
  change Replay env s.pc (continuation s) sendAPI errorAPI phase u
    [.ordinary ⟨u.pc, none, none⟩] [] phase _ at moved
  change Replay env s.pc (continuation s) sendAPI errorAPI phase (outputStatus u)
    [.ordinary ⟨(outputStatus u).pc, none, none⟩] [] phase _ at released
  rw [pc] at moved
  rw [next] at released
  exact moved.append released

end Discv5.ShellSend.ARM64.Windows
