import Proofs.Discv5ShellNowARM64LinuxReplay
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within)

def pushed (s : State) : State := (s.writeReg64 .sp (buffer s)).advancePC
def clockId (s : State) : State := ((pushed s).writeReg64 .x0 1).advancePC
def clockAddress (s : State) : State := ((clockId s).writeReg64 .x1 (buffer s)).advancePC
def ready (s : State) : State := ((clockAddress s).writeReg64 (.gpr 8) 113).advancePC

def clocked (c : Completion) (s : State) : State :=
  (((ready s).setMem (c.memory s.mem (buffer s))).writeReg64 .x0 c.reply.status).advancePC

theorem site_advance (pc : Address) (site : Nat) : sitePC pc site + 4#64 = sitePC pc (site+1) := by
  unfold sitePC
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

theorem clock_effect (c : Completion) {s : State} (entry : Entry s) :
    (program s.pc c).evalInst instructions[4]! (ready s) = clocked c s := by
  have arguments : (ready s).readReg64 (.gpr 8) = 113#64 ∧ (ready s).readReg64 .x0 = 1#64 ∧
      (ready s).readReg64 .x1 = (ready s).sp ∧ (ready s).mem.canWrite (ready s).sp 16 = true :=
    ⟨rfl, rfl, rfl, entry.stackWrite⟩
  change evalSvc (clockBoundary c) (ready s) = clocked c s
  unfold evalSvc clockBoundary
  rw [if_pos arguments]
  change {clocked c s with
      mem := ⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else (c.memory s.mem (buffer s)).cells a⟩,
      tpidrEl0 := s.tpidrEl0, symtab := s.symtab} = clocked c s
  rw [restore_frozen c (buffer s) s.mem entry.stackWrite]
  rfl

theorem prepare (c : Completion) {s : State} (entry : Entry s) :
    Prefix s.pc (continuation s) c s
      [quiet s 0, quiet s 1, quiet s 2, quiet s 3, trap s c] (clocked c s) := by
  have raw : Frame (buffer s) s.mem s.mem := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have s0 : s.pc = sitePC s.pc 0 := by simp [sitePC]
  have s1 : (pushed s).pc = sitePC s.pc 1 := rfl
  have s2 : (clockId s).pc = sitePC s.pc 2 := by change sitePC s.pc 1 + 4#64 = _; apply site_advance
  have s3 : (clockAddress s).pc = sitePC s.pc 3 := by change (clockId s).pc + 4#64 = _; rw [s2, site_advance]
  have s4 : (ready s).pc = sitePC s.pc 4 := by change (clockAddress s).pc + 4#64 = _; rw [s3, site_advance]
  have push := retire c entry ⟨0, by decide⟩ s0 entry.running raw
    (show (program s.pc c).evalInst instructions[0]! s = pushed s from
      Discv5.Action.ARM64.sub_imm s.pc s .sp .sp 16)
  have id := retire c entry ⟨1, by decide⟩ s1 entry.running raw
    (show (program s.pc c).evalInst instructions[1]! (pushed s) = clockId s from rfl)
  have address := retire c entry ⟨2, by decide⟩ s2 entry.running raw
    (show (program s.pc c).evalInst instructions[2]! (clockId s) = clockAddress s from by
      exact Discv5.Bucket.ARM64.add_imm s.pc (clockId s) .x1 .sp 0 |>.trans (by
        change ((clockId s).writeReg64 .x1 (buffer s + 0#64)).advancePC = _
        rw [BitVec.add_zero]
        rfl))
  have number := retire c entry ⟨3, by decide⟩ s3 entry.running raw
    (show (program s.pc c).evalInst instructions[3]! (clockAddress s) = ready s from rfl)
  have operation := retire c entry ⟨4, by decide⟩ s4 entry.running raw (clock_effect c entry)
  change Prefix s.pc (continuation s) c s [⟨s.pc, none, none⟩] (pushed s) at push
  change Prefix s.pc (continuation s) c (pushed s) [⟨(pushed s).pc, none, none⟩] (clockId s) at id
  change Prefix s.pc (continuation s) c (clockId s) [⟨(clockId s).pc, none, none⟩] (clockAddress s) at address
  change Prefix s.pc (continuation s) c (clockAddress s) [⟨(clockAddress s).pc, none, none⟩] (ready s) at number
  have first : (⟨s.pc, none, none⟩ : Observation) = quiet s 0 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) s0
  rw [first] at push
  rw [s1] at id
  rw [s2] at address
  rw [s3] at number
  change Prefix s.pc (continuation s) c (ready s)
    [⟨(ready s).pc, none, some (kernelEvent s c)⟩] (clocked c s) at operation
  rw [s4] at operation
  exact push.append (id.append (address.append (number.append operation)))

end Discv5.ShellNow.ARM64.Linux
