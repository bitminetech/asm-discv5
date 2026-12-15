import Proofs.Discv5ShellReceiveMacOSArm64Stub
import Proofs.Discv5BucketARM64Execute
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.ARM64 (savePair)

def helperPath (i : Image (BitVec 32)) : List Instr :=
  [.ldrLit .W32 false (.gpr 16) 8, .b (armCommon - (i.helper + 4))]

theorem helper_encoding {i : Image (BitVec 32)} (member : i ∈ armImages)
    (delayed : i.eager = false) :
    (i.helperCode.take 2).map decode = (helperPath i).map some ∧
      i.helperCode[2]?.map BitVec.toNat = some i.bindIndex := by
  have checked := List.all_eq_true.mp arm_helpers _ member
  simp only [delayed, Bool.false_eq_true, if_false] at checked
  unfold armHelperCheck at checked
  split at checked
  · rename_i load branch data list
    obtain ⟨⟨first, second⟩, datum⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    simp only [beq_iff_eq] at first second
    rw [list]
    simp [helperPath, first, second, of_decide_eq_true datum]
  · cases checked

set_option maxRecDepth 6000 in
theorem helper_execution (p : Program) (i : Image (BitVec 32)) (s : State)
    (slide : Address) (pc : s.pc = i.helper + slide)
    (readable : s.mem.canRead (s.pc + 8#64) 4 = true)
    (value : s.mem.read32 (s.pc + 8#64) = BitVec.ofNat 32 i.bindIndex) :
    (helperPath i).foldl (fun u ins => p.evalInst ins u) s =
      (s.writeReg64 (.gpr 16) ((BitVec.ofNat 32 i.bindIndex).zeroExtend 64)).setPC (armCommon + slide) := by
  dsimp only [helperPath, List.foldl_cons, List.foldl_nil]
  let loaded := (s.writeReg64 (.gpr 16) ((BitVec.ofNat 32 i.bindIndex).zeroExtend 64)).advancePC
  have effect : p.evalInst (.ldrLit .W32 false (.gpr 16) 8) s = loaded := by
    change (if !(s.mem.canRead (s.pc + 8#64) 4) then _ else _) = _
    rw [readable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    have result : s.mem.read32 (s.pc + 8) = BitVec.ofNat 32 i.bindIndex := value
    rw [result]
    simp [loaded, State.writeReg]
  rw [effect]
  change loaded.setPC (loaded.pc + (armCommon - (i.helper + 4))) = _
  have target : loaded.pc + (armCommon - (i.helper + 4)) = armCommon + slide := by
    change s.pc + 4 + (armCommon - (i.helper + 4)) = _
    rw [pc]
    have cancel (a b d : BitVec 64) : a + d + 4 + (b - (a + 4)) = b + d := by
      calc
        a + d + 4 + (b - (a + 4)) = (b + d) + ((a + 4) - (a + 4)) := by
          simp only [BitVec.sub_eq_add_neg]
          ac_rfl
        _ = b + d := by simp
    exact cancel i.helper armCommon slide
  rw [target]
  rfl

def commonPath : List Instr :=
  [.adr true (.gpr 17) 0x9000, .addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false,
   .stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16)), .adr true (.gpr 16) 0x5000,
   .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0x38), .br (.gpr 16)]

theorem common_encoding : armCommonCode.map decode = commonPath.map some := by decide +kernel

def commonCookie (s : State) : Address := page s.pc + 0x9000 + 0x108
def commonPointer (s : State) : Address := page (s.pc + 12) + 0x5000 + 0x38

theorem common_slides (s : State) (slide : Address) (pc : s.pc = armCommon + slide)
    (aligned : slide &&& 0xfff#64 = 0#64) :
    commonCookie s = armCookie + slide ∧ commonPointer s = armBinderSlot + slide := by
  constructor
  · rw [commonCookie, pc, slide_page _ _ aligned]
    rw [show page armCommon + slide + 0x9000 + 0x108 =
      (page armCommon + 0x9000 + 0x108) + slide by ac_rfl]
    rfl
  · rw [commonPointer, pc, show armCommon + slide + 12 = (armCommon + 12) + slide by ac_rfl,
      slide_page _ _ aligned]
    rw [show page (armCommon + 12) + slide + 0x5000 + 0x38 =
      (page (armCommon + 12) + 0x5000 + 0x38) + slide by ac_rfl]
    rfl

def binderParcel (s : State) : State :=
  let prep := s.writeReg64 (.gpr 17) (commonCookie s)
  (savePair prep (s.sp - 16) (.gpr 16) (.gpr 17)).writeReg64 .sp (s.sp - 16)

set_option maxRecDepth 6500 in
theorem common_execution (base : Address) (s : State) (binder : Address)
    (aligned : s.spAligned = true)
    (stackLeft : s.mem.canWrite (s.sp - 16) 8 = true)
    (stackRight : s.mem.canWrite (s.sp - 16 + 8) 8 = true)
    (readable : (binderParcel s).mem.canRead (commonPointer s) 8 = true)
    (pointer : (binderParcel s).mem.read64 (commonPointer s) = binder) :
    commonPath.foldl (fun u ins => (Discv5.Bucket.ARM64.program base).evalInst ins u) s =
      ((binderParcel s).writeReg64 (.gpr 16) binder).setPC binder := by
  let p := Discv5.Bucket.ARM64.program base
  let pageSet := (s.writeReg64 (.gpr 17) (page s.pc + 0x9000)).advancePC
  let cookieSet := ((s.writeReg64 (.gpr 17) (commonCookie s)).advancePC).advancePC
  let staged := (binderParcel s).setPC (s.pc + 12)
  have pageStep : p.evalInst (.adr true (.gpr 17) 0x9000) s = pageSet := rfl
  have cookieStep : p.evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false) pageSet = cookieSet := by
    have outcome := Discv5.Bucket.ARM64.add_imm base pageSet (.gpr 17) (.gpr 17) 0x108
    change p.evalInst _ pageSet = _ at outcome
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
  change (stubPath 0x5000 0x38).foldl (fun u ins => p.evalInst ins u)
      (p.evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16)))
        (p.evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false)
          (p.evalInst (.adr true (.gpr 17) 0x9000) s))) = _
  rw [pageStep, cookieStep, stacked, stub_execution p staged 0x5000 0x38 binder readable pointer]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
