import Proofs.Discv5ShellReceiveMacOSArm64LazyHelper

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.Bucket.ARM64 (savePair)

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

namespace Binding

variable {base slide binder : Address} {i : Image (BitVec 32)} {s t u : State} {m : Memory}

theorem common_preparation (base : Address) (a : Mapping slide i s.mem)
    (live : s.status = .Running) (pc : s.pc = armCommon + slide)
    (aligned : s.spAligned = true)
    (stackLeft : s.mem.canWrite (s.sp - 16) 8 = true)
    (stackRight : s.mem.canWrite (s.sp - 16 + 8) 8 = true) :
    ImportedExec base slide i s
      [⟨s.pc,none,none⟩, ⟨s.pc+4,none,none⟩, ⟨s.pc+4+4,none,some (s.sp-16,16)⟩]
      ((binderParcel s).setPC (s.pc+12)) := by
  let p := linkedProgram base
  let pageSet := (s.writeReg64 (.gpr 17) (page s.pc + 0x9000)).advancePC
  let cookieSet := ((s.writeReg64 (.gpr 17) (commonCookie s)).advancePC).advancePC
  let staged := (binderParcel s).setPC (s.pc + 12)
  have pageStep : p.evalInst (.adr true (.gpr 17) 0x9000) s = pageSet := rfl
  have cookieStep : p.evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false) pageSet = cookieSet := by
    have outcome := Discv5.Bucket.ARM64.add_imm base pageSet (.gpr 17) (.gpr 17) 0x108
    change p.evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false) pageSet = _ at outcome
    rw [outcome]
    simp [cookieSet, pageSet, commonCookie, State.writeReg64, State.readReg64, State.advancePC,
      RegFile.read, RegFile.write]
    funext i
    by_cases hi : i = 17#5 <;> simp [hi]
  have stacked : p.evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) cookieSet =
      staged := by
    change (if !cookieSet.spAligned then _ else _) = _
    have alignAgain : cookieSet.spAligned = true := aligned
    rw [alignAgain]
    change (if !(cookieSet.mem.canWrite (cookieSet.sp + (-16#64)) 8 &&
        cookieSet.mem.canWrite (cookieSet.sp + (-16#64) + 8) 8) then _ else _) = _
    have left : cookieSet.mem.canWrite (cookieSet.sp - 16#64) 8 = true := stackLeft
    have right : cookieSet.mem.canWrite (cookieSet.sp - 16#64 + 8) 8 = true := stackRight
    rw [← BitVec.sub_eq_add_neg, left, right]
    simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, if_false]
    change ((savePair cookieSet (cookieSet.sp + (-16#64)) (.gpr 16) (.gpr 17)).writeReg64 .sp
      (cookieSet.sp + (-16#64))).advancePC = staged
    rw [← BitVec.sub_eq_add_neg]
    have destination : s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    simp [staged, cookieSet, binderParcel, savePair, State.writeReg64, State.readReg64,
      State.setPC, State.setMem, State.advancePC, destination]

  obtain ⟨f,d⟩ := a.common 0
  obtain ⟨g,e⟩ := a.common 1
  obtain ⟨h,k⟩ := a.common 2
  refine retire_cons a f d live ?_ pageStep rfl ?_
  · change s.pc = armCommon + 0#64 + slide
    rw [BitVec.add_zero,pc]
  refine retire_cons (s := pageSet) a g e live ?_ cookieStep rfl ?_
  · change s.pc + 4#64 = armCommon + 4#64 + slide
    rw [pc]
    ac_rfl
  refine retire_cons (s := cookieSet) a h k live ?_ stacked ?_ (.done _)
  · change s.pc + 4#64 + 4#64 = armCommon + 8#64 + slide
    rw [pc,BitVec.add_assoc (armCommon+slide)]
    change armCommon + slide + 8#64 = _
    ac_rfl
  change Observation.mk (s.pc+4+4) none (some (s.sp + (-16#64),16)) =
    ⟨s.pc+4+4,none,some (s.sp-16,16)⟩
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem Mapping.parcel (a : Mapping slide i s.mem)
    (left : Separate slide i (s.sp-16)) (right : Separate slide i (s.sp-16+8)) :
    Mapping slide i (binderParcel s).mem := by
  let prep := s.writeReg64 (.gpr 17) (commonCookie s)
  exact (a.write left (prep.readReg64 (.gpr 16))).write right (prep.readReg64 (.gpr 17))

end Binding

end Discv5.ShellReceive.MacOS.ARM64
