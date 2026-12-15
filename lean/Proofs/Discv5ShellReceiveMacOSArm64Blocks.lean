import Proofs.Discv5ShellReceiveMacOSArm64AbsoluteArchive
import Proofs.Discv5BucketARM64Execute
import Proofs.Discv5ActionARM64Memory

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.Macos.Arm64AbsoluteArchive (words)

def decodedBlock (offset length : Nat) : List (Option Instr) :=
  (words.drop (offset / 4) |>.take length).map decode

def installInstructions : List Instr :=
  [.str .X64 .x0 (.Offset .sp 256),
   .adr false (.gpr 9) 696,
   .str .X64 .xzr (.Offset .sp 264),
   .addSubImm .W64 .ADD (.gpr 10) .sp 208 false,
   .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 232),
   .ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8),
   .str .X64 (.gpr 9) (.Offset .sp 248),
   .addSubImm .W64 .ADD (.gpr 9) .sp 232 false,
   .str .X64 (.gpr 9) (.Offset .x0 8),
   .ldr .W32 .W32 false .x0 (.Offset .sp 224),
   .moveWide .W64 .MOVZ .x1 0 0]

def registerInstructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 9) 1 0,
   .str .X64 (.gpr 9) (.Offset .sp 64),
   .moveWide .W32 .MOVN (.gpr 9) 6 0,
   .str .H16 (.gpr 9) (.Offset .sp 72),
   .moveWide .W32 .MOVZ (.gpr 9) 81 0,
   .str .H16 (.gpr 9) (.Offset .sp 74),
   .moveWide .W32 .MOVZ (.gpr 9) 392 0,
   .str .W32 (.gpr 9) (.Offset .sp 76),
   .stp .W64 (.gpr 24) .xzr (.Offset .sp 80),
   .stp .W64 .xzr .xzr (.Offset .sp 96),
   .ldr .W32 .W32 false .x0 (.Offset .sp 208),
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .moveWide .W32 .MOVZ .x2 1 0,
   .addSubImm .W64 .ADD (.gpr 3) .sp 112 false,
   .moveWide .W32 .MOVZ (.gpr 4) 1 0,
   .moveWide .W32 .MOVZ (.gpr 5) 1 0,
   .moveWide .W64 .MOVZ (.gpr 6) 0 0]

def unlinkInstructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 256),
   .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 248),
   .str .X64 (.gpr 9) (.Offset (.gpr 10) 8),
   .addSubImm .W64 .ADD .x0 .sp 208 false]

theorem decoded_install : decodedBlock 0xc0 11 = installInstructions.map some := by decide +kernel
theorem decoded_register : decodedBlock 0xf0 17 = registerInstructions.map some := by decide +kernel
theorem decoded_unlink : decodedBlock 0x258 4 = unlinkInstructions.map some := by decide +kernel
theorem decoded_cancel_callback : decodedBlock 0x39c 1 = [some (.b 0)] := by decide +kernel

/-- The handler ADR uses the executing PC, so the encoded offset targets the
cleanup callback in this exact receive body, including after relocation. -/
theorem callback_pc (base : BitVec 64) : base + 0xc4 + 696 = base + 0x37c := by
  rw [BitVec.add_assoc]
  rfl

def timerRecord (m : Memory) (stack due : BitVec 64) : Memory :=
  let ident := m.write64 (stack + 64) 1
  let filter := ident.write16 (stack + 72) (-7)
  let flags := filter.write16 (stack + 74) 81
  let timerFlags := flags.write32 (stack + 76) 392
  let data := timerFlags.write64 (stack + 80) due
  let userData := data.write64 (stack + 88) 0
  let ext := userData.write64 (stack + 96) 0
  ext.write64 (stack + 104) 0

def timerArgs (s : State) (descriptor : BitVec 32) : State :=
  let q := s.writeReg .W32 .x0 (descriptor.zeroExtend 64)
  let changeList := q.writeReg64 .x1 (s.sp + 64)
  let changeCount := changeList.writeReg32 .x2 1
  let eventList := changeCount.writeReg64 (.gpr 3) (s.sp + 112)
  let eventCount := eventList.writeReg32 (.gpr 4) 1
  let flags := eventCount.writeReg32 (.gpr 5) 1
  flags.writeReg64 (.gpr 6) 0

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

theorem localLoad32 (base : Address) (s : State) (reg : Reg) (off : Address)
    (aligned : s.spAligned = true) (granted : s.mem.canRead (s.sp + off) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false reg (.Offset .sp off)) s =
      (s.writeReg .W32 reg ((s.mem.read32 (s.sp + off)).zeroExtend 64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 4) then _ else _) = _
  rw [granted]
  rfl

theorem addImmediate (base : Address) (s : State) (destination source : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD destination source imm false) s =
      (s.writeReg64 destination (s.readReg64 source + imm.zeroExtend 64)).advancePC := by
  exact Discv5.Bucket.ARM64.add_imm base s destination source imm

set_option maxHeartbeats 1600000 in
theorem timer_arg_execution (base : Address) (s : State)
    (aligned : s.spAligned = true) (granted : s.mem.canRead (s.sp + 208) 4 = true) :
    ((registerInstructions.drop 10).foldl (fun cpu ins => (program base).evalInst ins cpu) s) =
      { timerArgs s (s.mem.read32 (s.sp + 208)) with pc := s.pc + 28 } := by
  simp only [registerInstructions, List.drop_succ_cons, List.drop_zero, List.foldl_cons, List.foldl_nil]
  rw [localLoad32 base s .x0 208 aligned granted]
  simp only [addImmediate]
  suffices ((((((s.pc + 4) + 4) + 4) + 4) + 4) + 4) + 4 = s.pc + 28 by
    exact congrArg (fun pc => { timerArgs s (s.mem.read32 (s.sp + 208)) with pc := pc }) this
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rfl

theorem localStore (base : Address) (s : State) (width : MemWidth) (reg : Reg) (off : Address)
    (aligned : s.spAligned = true) (granted : s.mem.canWrite (s.sp + off) width.bytes = true) :
    (program base).evalInst (.str width reg (.Offset .sp off)) s =
      (s.setMem (s.mem.writeSized width (s.sp + off) (s.readReg64 reg))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) width.bytes) then _ else _) = _
  rw [granted]
  rfl

theorem storePair (base : Address) (s : State) (off : Address) (a b : Reg)
    (alignment : s.spAligned = true)
    (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s =
      (Discv5.Bucket.ARM64.savePair s (s.sp + off) a b).advancePC :=
  Discv5.Bucket.ARM64.save_offset base s off a b alignment left right

def setTimerField (s : State) (width : MemWidth) (off value : Address) : State :=
  {s.writeReg64 (.gpr 9) value with
    mem := s.mem.writeSized width (s.sp + off) value
    pc := s.pc + 8}

theorem timerFieldEffect (base : Address) (s : State) (width : MemWidth)
    (off value : Address) (registerWidth : Width) (move : MoveWideOp)
    (imm : BitVec 16)
    (decodeValue :
      (if registerWidth = .W32 then
        ((if move = .MOVN then ~~~(imm.zeroExtend 64) else imm.zeroExtend 64).truncate 32).zeroExtend 64
       else if move = .MOVN then ~~~(imm.zeroExtend 64) else imm.zeroExtend 64) = value)
    (plain : move = .MOVZ ∨ move = .MOVN)
    (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + off) width.bytes = true) :
    (program base).evalInst (.str width (.gpr 9) (.Offset .sp off))
        ((program base).evalInst (.moveWide registerWidth move (.gpr 9) imm 0) s) =
      setTimerField s width off value := by
  have moveEffect : (program base).evalInst (.moveWide registerWidth move (.gpr 9) imm 0) s =
      (s.writeReg64 (.gpr 9) value).advancePC := by
    rw [← decodeValue]
    rcases plain with rfl | rfl <;> cases registerWidth
    · simp [Program.evalInst, execInstWithSvc, State.writeReg, BitVec.shiftLeft_zero]
    · simp [Program.evalInst, execInstWithSvc, State.writeReg, BitVec.shiftLeft_zero]
    · simp [Program.evalInst, execInstWithSvc, State.writeReg, BitVec.shiftLeft_zero]
    · simp [Program.evalInst, execInstWithSvc, State.writeReg, BitVec.shiftLeft_zero]
  rw [moveEffect]
  rw [localStore base (s.writeReg64 (.gpr 9) value).advancePC width (.gpr 9) off aligned writable]
  change {s.writeReg64 (.gpr 9) value with
      mem := s.mem.writeSized width (s.sp + off) (s.regs.write 9 value |>.read 9)
      pc := s.pc + 4 + 4} = setTimerField s width off value
  unfold setTimerField
  simp [RegFile.read, RegFile.write, BitVec.add_assoc]

def timerIdent (s : State) := setTimerField s .X64 64 1
def timerFilter (s : State) := setTimerField (timerIdent s) .H16 72 0x00000000fffffff9
def timerFlagsField (s : State) := setTimerField (timerFilter s) .H16 74 81
def timerFFlags (s : State) := setTimerField (timerFlagsField s) .W32 76 392

def timerPairs (s : State) : State :=
  let first := (Discv5.Bucket.ARM64.savePair s (s.sp + 80) (.gpr 24) .xzr).advancePC
  (Discv5.Bucket.ARM64.savePair first (first.sp + 96) .xzr .xzr).advancePC

set_option maxHeartbeats 3600000 in
theorem timer_field_execution (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (ident : s.mem.canWrite (s.sp + 64) 8 = true)
    (filter : (timerIdent s).mem.canWrite (s.sp + 72) 2 = true)
    (flags : (timerFilter s).mem.canWrite (s.sp + 74) 2 = true)
    (timerFlags : (timerFlagsField s).mem.canWrite (s.sp + 76) 4 = true)
    (data : (timerFFlags s).mem.canWrite (s.sp + 80) 8 = true)
    (userData : (timerFFlags s).mem.canWrite (s.sp + 80 + 8) 8 = true)
    (extFirst : ((Discv5.Bucket.ARM64.savePair (timerFFlags s) (s.sp + 80)
        (.gpr 24) .xzr).advancePC).mem.canWrite (s.sp + 96) 8 = true)
    (extSecond : ((Discv5.Bucket.ARM64.savePair (timerFFlags s) (s.sp + 80)
        (.gpr 24) .xzr).advancePC).mem.canWrite (s.sp + 96 + 8) 8 = true) :
    ((registerInstructions.take 10).foldl (fun cpu ins => (program base).evalInst ins cpu) s) =
      timerPairs (timerFFlags s) := by
  simp only [registerInstructions, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
  rw [timerFieldEffect base s .X64 64 1 .W64 .MOVZ 1 rfl (Or.inl rfl) aligned ident]
  rw [← show timerIdent s = setTimerField s .X64 64 1 from rfl]
  rw [timerFieldEffect base (timerIdent s) .H16 72 0x00000000fffffff9 .W32 .MOVN 6
    rfl (Or.inr rfl) aligned filter]
  rw [← show timerFilter s = setTimerField (timerIdent s) .H16 72 0x00000000fffffff9 from rfl]
  rw [timerFieldEffect base (timerFilter s) .H16 74 81 .W32 .MOVZ 81
    rfl (Or.inl rfl) aligned flags]
  rw [← show timerFlagsField s = setTimerField (timerFilter s) .H16 74 81 from rfl]
  rw [timerFieldEffect base (timerFlagsField s) .W32 76 392 .W32 .MOVZ 392
    rfl (Or.inl rfl) aligned timerFlags]
  rw [← show timerFFlags s = setTimerField (timerFlagsField s) .W32 76 392 from rfl]
  rw [storePair base (timerFFlags s) 80 (.gpr 24) .xzr aligned data userData]
  unfold timerPairs
  exact storePair base _ 96 .xzr .xzr aligned extFirst extSecond

theorem timer_memory (s : State) :
    (timerPairs (timerFFlags s)).mem = timerRecord s.mem s.sp (s.readReg64 (.gpr 24)) := by
  simp only [timerPairs, timerFFlags, timerFlagsField, timerFilter, timerIdent, setTimerField,
    Discv5.Bucket.ARM64.savePair, State.advancePC, State.setMem,
    State.writeReg64, State.readReg64, RegFile.write, RegFile.read, Memory.writeSized,
    BitVec.add_assoc, BitVec.reduceAdd]
  rfl

theorem writeSized_perm (m : Memory) (width : MemWidth) (address value byte : Address) :
    (m.writeSized width address value).perm byte = m.perm byte := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64,
    Discv5.StoreBE.ARM64.write8_perm]

theorem setTimerField_writable (s : State) (width : MemWidth) (offset value address : Address)
    (length : Nat) :
    (setTimerField s width offset value).mem.canWrite address length = s.mem.canWrite address length := by
  unfold Memory.canWrite
  apply Discv5.Action.ARM64.write_permission
  intro byte
  exact writeSized_perm s.mem width (s.sp + offset) value byte

theorem savePair_writable (s : State) (addr : Address) (a b : Reg) (address : Address) (length : Nat) :
    (Discv5.Bucket.ARM64.savePair s addr a b).advancePC.mem.canWrite address length =
      s.mem.canWrite address length := by
  unfold Memory.canWrite
  apply Discv5.Action.ARM64.write_permission
  intro byte
  exact (writeSized_perm _ .X64 (addr + 8) _ byte).trans (writeSized_perm _ .X64 addr _ byte)

theorem timer_fields_from_grant (base : Address) (s : State)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + 64) 48 = true) :
    (((registerInstructions.take 10).foldl (fun cpu ins => (program base).evalInst ins cpu) s).mem) =
      timerRecord s.mem s.sp (s.readReg64 (.gpr 24)) := by
  have slice (off width : Nat) (fit : off + width ≤ 48) :
      s.mem.canWrite (s.sp + (64 + BitVec.ofNat 64 off)) width = true := by
    rw [← BitVec.add_assoc]
    exact Discv5.Action.ARM64.slice_write s.mem (s.sp + 64) 48 off width writable fit
  rw [timer_field_execution base s aligned]
  · exact timer_memory s
  all_goals try simp only [timerIdent, timerFilter, timerFlagsField, timerFFlags,
    savePair_writable, setTimerField_writable]
  · exact slice 0 8 (by decide)
  · exact slice 8 2 (by decide)
  · exact slice 10 2 (by decide)
  · exact slice 12 4 (by decide)
  · exact slice 16 8 (by decide)
  · rw [BitVec.add_assoc]
    exact slice 24 8 (by decide)
  · exact slice 32 8 (by decide)
  · rw [BitVec.add_assoc]
    exact slice 40 8 (by decide)

theorem stackLoad64 (base : Address) (s : State) (reg : Reg) (off : Address)
    (aligned : s.spAligned = true) (granted : s.mem.canRead (s.sp + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false reg (.Offset .sp off)) s =
      (s.writeReg64 reg (s.mem.read64 (s.sp + off))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8) then _ else _) = _
  rw [granted]
  rfl

theorem threadStore64 (base : Address) (s : State) (src pointer : BitVec 5) (off : Address)
    (granted : s.mem.canWrite (s.readReg64 (.gpr pointer) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr src) (.Offset (.gpr pointer) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr pointer) + off) (s.readReg64 (.gpr src)))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 (.gpr pointer) + off) 8) then _ else _) = _
  rw [granted]
  rfl

def loadUnlinkFields (s : State) : State :=
  let thread := (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp + 256))).advancePC
  (thread.writeReg64 (.gpr 9) (s.mem.read64 (s.sp + 248))).advancePC

def restoredHead (s : State) : State :=
  let u := loadUnlinkFields s
  (u.setMem (s.mem.write64 (s.mem.read64 (s.sp + 256) + 8)
    (s.mem.read64 (s.sp + 248)))).advancePC

set_option maxHeartbeats 1800000 in
theorem unlink_execution (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (threadReadable : s.mem.canRead (s.sp + 256) 8 = true)
    (headReadable : s.mem.canRead (s.sp + 248) 8 = true)
    (threadWritable : s.mem.canWrite (s.mem.read64 (s.sp + 256) + 8) 8 = true) :
    unlinkInstructions.foldl (fun cpu ins => (program base).evalInst ins cpu) s =
      let u := restoredHead s
      (u.writeReg64 .x0 (s.sp + 208)).advancePC := by
  simp only [unlinkInstructions, List.foldl_cons, List.foldl_nil]
  rw [stackLoad64 base s (.gpr 10) 256 aligned threadReadable]
  rw [stackLoad64 base (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp + 256))).advancePC
    (.gpr 9) 248 aligned headReadable]
  have thread : (loadUnlinkFields s).readReg64 (.gpr 10) = s.mem.read64 (s.sp + 256) := by
    simp [loadUnlinkFields, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have head : (loadUnlinkFields s).readReg64 (.gpr 9) = s.mem.read64 (s.sp + 248) := by
    simp [loadUnlinkFields, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  change (program base).evalInst _ ((program base).evalInst _ (loadUnlinkFields s)) = _
  have atThread : (loadUnlinkFields s).mem.canWrite ((loadUnlinkFields s).readReg64 (.gpr 10) + 8) 8 = true := by
    rw [thread]
    exact threadWritable
  rw [threadStore64 base (loadUnlinkFields s) 9 10 8 atThread, thread, head]
  change (program base).evalInst _ (restoredHead s) = _
  exact addImmediate base (restoredHead s) .x0 .sp 208

def selectInstructions : List Instr :=
  [.addSubImm .W32 .ADD .x0 (.gpr 24) 1 false,
   .ldr .W64 .X64 false .x1 (.Offset .sp 264),
   .moveWide .W64 .MOVZ .x2 0 0,
   .moveWide .W64 .MOVZ (.gpr 3) 0 0,
   .moveWide .W64 .MOVZ (.gpr 4) 0 0]

theorem decoded_select : decodedBlock 0x1f8 5 = selectInstructions.map some := by decide +kernel

theorem selectArgExecution (base : Address) (s : State)
    (aligned : s.spAligned = true) (granted : s.mem.canRead (s.sp + 264) 8 = true) :
    let out := selectInstructions.foldl (fun cpu ins => (program base).evalInst ins cpu) s
    out.pc = s.pc + 20 ∧ out.mem = s.mem ∧
      out.readReg64 .x0 = (((s.readReg64 (.gpr 24)).truncate 32) + 1).zeroExtend 64 ∧
      out.readReg64 .x1 = s.mem.read64 (s.sp + 264) ∧ out.readReg64 .x2 = 0 ∧
      out.readReg64 (.gpr 3) = 0 ∧ out.readReg64 (.gpr 4) = 0 := by
  simp only [selectInstructions, List.foldl_cons, List.foldl_nil]
  let first := (program base).evalInst (.addSubImm .W32 .ADD .x0 (.gpr 24) 1 false) s
  have firstMem : first.mem = s.mem := rfl
  have firstSp : first.sp = s.sp := rfl
  rw [stackLoad64 base first .x1 264 (by rwa [show first.spAligned = s.spAligned by rfl])
    (by rwa [firstSp, firstMem])]
  have firstEffect : first =
      (s.writeReg32 .x0 (((s.readReg64 (.gpr 24)).truncate 32) + 1)).advancePC := by
    have add32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
      change (0#33 + (b.setWidth 33 + a.setWidth 33)).setWidth 32 = _
      rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.add_comm]
    change (s.writeReg .W32 .x0 ((AddWithCarry32
      (((s.readReg64 (.gpr 24)).truncate 32).zeroExtend 64 |>.truncate 32) 1 false).1.zeroExtend 64)).advancePC = _
    rw [add32]
    simp [State.writeReg, State.writeReg32]
  rw [firstEffect]
  simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg, State.writeReg32,
    State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

end Discv5.ShellReceive.MacOS.ARM64
