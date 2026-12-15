import Proofs.Discv5ShellReceiveMacOSArm64Padding
import Proofs.Discv5ShellReceiveMacOSArm64Segment

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def idleBlock : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 10) 24 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 21) 0),
   .moveWide .W64 .MOVZ (.gpr 10) 8 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 21) 8),
   .str .X64 (.gpr 9) (.Offset (.gpr 21) 16)]

def packetBlock : List Instr :=
  [.str .X64 (.gpr 22) (.Offset (.gpr 21) 48),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 22) 63 false,
   .logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8),
   .str .X64 (.gpr 9) (.Offset (.gpr 21) 0),
   .moveWide .W64 .MOVZ (.gpr 10) 1 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 21) 8),
   .addSubImm .W64 .ADD (.gpr 10) (.gpr 21) 56 false,
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 11) (.gpr 21) (.gpr 9) .LSL 0]

theorem idle_block_image : ((Linked.words.drop (848 / 4)).take 5).map decode =
    idleBlock.map some := by decide +kernel

theorem packet_block_image : ((Linked.words.drop (784 / 4)).take 9).map decode =
    packetBlock.map some := by decide +kernel

def idleSize (s : State) : State := (s.writeReg64 (.gpr 10) 24).advancePC
def idleSized (s : State) : State :=
  ((idleSize s).setMem (s.mem.write64 (s.readReg64 (.gpr 21)) 24)).advancePC
def idleKind (s : State) : State := ((idleSized s).writeReg64 (.gpr 10) 8).advancePC
def idleKinded (s : State) : State :=
  ((idleKind s).setMem ((idleKind s).mem.write64 (s.readReg64 (.gpr 21) + 8) 8)).advancePC
def idleWritten (s : State) : State :=
  ((idleKinded s).setMem ((idleKinded s).mem.write64 (s.readReg64 (.gpr 21) + 16)
    (s.readReg64 (.gpr 9)))).advancePC

theorem idle_execution (base : Address) (s : State)
    (grantSize : s.mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (idleSized s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true)
    (grantError : (idleKinded s).mem.canWrite (s.readReg64 (.gpr 21) + 16) 8 = true) :
    idleBlock.foldl (fun t ins => (linkedProgram base).evalInst ins t) s = idleWritten s := by
  have a : (linkedProgram base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 24 0) s = idleSize s := rfl
  have b := Discv5.Action.ARM64.store_gpr base (idleSize s) 10 21 0#64 (by
    change s.mem.canWrite (s.readReg64 (.gpr 21) + 0#64) 8 = true
    rwa [BitVec.add_zero])
  rw [BitVec.add_zero] at b
  have b' : (linkedProgram base).evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 21) 0)) (idleSize s) =
      idleSized s := b
  have c : (linkedProgram base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 8 0) (idleSized s) = idleKind s := rfl
  have d : (linkedProgram base).evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 21) 8)) (idleKind s) =
      idleKinded s := Discv5.Action.ARM64.store_gpr base _ 10 21 8 grantKind
  have e : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 16)) (idleKinded s) =
      idleWritten s := Discv5.Action.ARM64.store_gpr base _ 9 21 16 grantError
  simp only [idleBlock, List.foldl_cons, List.foldl_nil, a, b', c, d, e]

theorem idle_effect (s : State) :
    let out := s.readReg64 (.gpr 21)
    let t := idleWritten s
    t.mem = ((s.mem.write64 out 24).write64 (out + 8) 8).write64 (out + 16) (s.readReg64 (.gpr 9)) ∧
      t.pc = s.pc + 20 := by
  refine ⟨rfl, ?_⟩
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rfl

def packetLength (s : State) : State :=
  (s.setMem (s.mem.write64 (s.readReg64 (.gpr 21) + 48) (s.readReg64 (.gpr 22)))).advancePC
def roundingInput (s : State) : State :=
  ((packetLength s).writeReg64 (.gpr 9) (s.readReg64 (.gpr 22) + 63)).advancePC
def packetRound (s : State) : State :=
  ((roundingInput s).writeReg64 (.gpr 9) (rounded (s.readReg64 (.gpr 22)))).advancePC
def packetSize (s : State) : State :=
  ((packetRound s).setMem ((packetRound s).mem.write64 (s.readReg64 (.gpr 21))
    (rounded (s.readReg64 (.gpr 22))))).advancePC
def packetKind (s : State) : State := ((packetSize s).writeReg64 (.gpr 10) 1).advancePC
def packetWritten (s : State) : State :=
  ((packetKind s).setMem ((packetKind s).mem.write64 (s.readReg64 (.gpr 21) + 8) 1)).advancePC

def paddingEntry (s : State) : State :=
  let payload := ((packetWritten s).writeReg64 (.gpr 10) (s.readReg64 (.gpr 21) + 56)).advancePC
  let left := (payload.writeReg64 (.gpr 10) (s.readReg64 (.gpr 21) + 56 + s.readReg64 (.gpr 22))).advancePC
  (left.writeReg64 (.gpr 11) (s.readReg64 (.gpr 21) + rounded (s.readReg64 (.gpr 22)))).advancePC

set_option maxHeartbeats 2500000 in
theorem packet_execution (base : Address) (s : State)
    (grantLength : s.mem.canWrite (s.readReg64 (.gpr 21) + 48) 8 = true)
    (grantSize : (packetRound s).mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (grantKind : (packetKind s).mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true) :
    packetBlock.foldl (fun t ins => (linkedProgram base).evalInst ins t) s = paddingEntry s := by
  have a : (linkedProgram base).evalInst (.str .X64 (.gpr 22) (.Offset (.gpr 21) 48)) s =
      packetLength s := Discv5.Action.ARM64.store_gpr base _ 22 21 48 grantLength
  have b : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 22) 63 false)
      (packetLength s) = roundingInput s := Discv5.Bucket.ARM64.add_imm base _ _ _ _
  have c : (linkedProgram base).evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8))
      (roundingInput s) = packetRound s := rfl
  have sizeGrant : (packetRound s).mem.canWrite ((packetRound s).readReg64 (.gpr 21) + 0#64) 8 =
      true := by rwa [BitVec.add_zero]
  have dRaw := Discv5.Action.ARM64.store_gpr base (packetRound s) 9 21 0#64 sizeGrant
  rw [BitVec.add_zero] at dRaw
  have d : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0))
      (packetRound s) = packetSize s := dRaw
  have e : (linkedProgram base).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 1 0)
      (packetSize s) = packetKind s := rfl
  have f : (linkedProgram base).evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 21) 8))
      (packetKind s) = packetWritten s := Discv5.Action.ARM64.store_gpr base _ 10 21 8 grantKind
  have g : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 21) 56 false)
      (packetWritten s) = ((packetWritten s).writeReg64 (.gpr 10) (s.readReg64 (.gpr 21) + 56)).advancePC :=
    Discv5.Bucket.ARM64.add_imm base _ _ _ _
  simp only [packetBlock, List.foldl_cons, List.foldl_nil, a, b, c, d, e, f, g]
  have plus (t : State) (dst left right : Reg) :
      (linkedProgram base).evalInst (.addSubShift .W64 .ADD dst left right .LSL 0) t =
        (t.writeReg64 dst (t.readReg64 left + t.readReg64 right)).advancePC := by
    change (t.writeReg64 dst (AddWithCarry64 (t.readReg64 left)
      (t.readReg64 right <<< 0) false).1).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rw [show (AddWithCarry64 (t.readReg64 left) (t.readReg64 right) false).1 =
        t.readReg64 left + t.readReg64 right by
      change (0#65 + ((t.readReg64 right).setWidth 65 + (t.readReg64 left).setWidth 65)).setWidth 64 = _
      rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]]
  rw [plus, plus]
  rfl

theorem packet_effect (s : State) :
    let out := s.readReg64 (.gpr 21)
    let len := s.readReg64 (.gpr 22)
    let t := paddingEntry s
    t.mem = ((s.mem.write64 (out + 48) len).write64 out (rounded len)).write64 (out + 8) 1 ∧
      t.pc = s.pc + 36 ∧ t.readReg64 (.gpr 10) = out + 56 + len ∧
      t.readReg64 (.gpr 11) = out + rounded len := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
