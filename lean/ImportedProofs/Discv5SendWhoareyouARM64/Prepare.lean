import ImportedProofs.Discv5SendWhoareyouARM64.Image
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64 DataAccess instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code frameMem writeWords_canWrite)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def maskInput (scratch : Address) : Address := scratch + 11016#64
def maskOutput (scratch : Address) : Address := maskInput scratch + 80#64
def packetList (scratch : Address) : Address := scratch + 6776#64

def listHeader (m : Memory) (base extent count : Address) : Memory :=
  (((m.write64 (base + 16#64) count).write64 base extent).write64 (base + 8#64) 24#64)

theorem listHeader_canWrite (m : Memory) (base extent count ptr : Address) (n : Nat) :
    (listHeader m base extent count).canWrite ptr n = m.canWrite ptr n := by
  simp only [listHeader, canWrite_write64]

def headerPrepared (s : State) : State :=
  let scratch := s.readReg64 .x0
  let slot := s.readReg64 .x1
  let input := maskInput scratch
  let output := maskOutput scratch
  let frame := enteredState s 96#64
  let m := listHeader (listHeader frame.mem input 72#64 47#64) output 72#64 0#64
  let regs := ((frame.writeReg64 .x28 scratch).writeReg64 .x19 slot)
  let regs := (((regs.writeReg64 .x20 input).writeReg64 .x21 output).writeReg64 .x9 47#64)
  let regs := (((regs.writeReg64 .x17 24#64).writeReg64 .x0 (input + 24#64))
    |>.writeReg64 .x1 (slot + 88#64)).writeReg64 .x2 47#64
  (regs.setMem m).setPC (s.pc + 104#64)

private def mov (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
private def imm (dst : Reg) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ dst value 0
private def add (dst src : Reg) (value : BitVec 12) : Instr := .addSubImm .W64 .ADD dst src value false
private def store (src dst : Reg) (off : Address) : Instr := .str .X64 src (.Offset dst off)

private def headerBody : List Instr :=
  [mov .x28 .x0, mov .x19 .x1, imm .x20 11016, .addSubShift .W64 .ADD .x20 .x28 .x20 .LSL 0,
   add .x21 .x20 80, imm .x9 47, store .x9 .x20 16, imm .x17 72, store .x17 .x20 0,
   imm .x17 24, store .x17 .x20 8, store .xzr .x21 16, imm .x17 72, store .x17 .x21 0,
   imm .x17 24, store .x17 .x21 8, add .x0 .x20 24, add .x1 .x19 88, imm .x2 47]

private theorem header_decoded :
    Fragment.prepareHeader.operations = saveCode 96#64 ++ headerBody := by decide +kernel

theorem trace_append (a b : List Instr) (s : State) :
    decodedEvents (a ++ b) s = decodedEvents a s ++ decodedEvents b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, decodedEvents, runDecoded, ih]

def byteListStores (base : Address) : List DataAccess :=
  [⟨true, base + 16#64, 8⟩, ⟨true, base, 8⟩, ⟨true, base + 8#64, 8⟩]

theorem header_accesses (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (saveWrites : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (scratchWrites : ∀ offset ∈ [11016, 11024, 11032, 11096, 11104, 11112],
      s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 offset) 8 = true) :
    (decodedEvents Fragment.prepareHeader.operations s).flatMap (·.accesses) =
      (Crypto.HMACSHA256.ARM64.frameEnterEvents s.pc s.sp 96#64).flatMap (·.accesses) ++
      byteListStores (maskInput (s.readReg64 .x0)) ++ byteListStores (maskOutput (s.readReg64 .x0)) := by
  have input0 := scratchWrites 11016 (by decide)
  have input8 := scratchWrites 11024 (by decide)
  have input16 := scratchWrites 11032 (by decide)
  have output0 := scratchWrites 11096 (by decide)
  have output8 := scratchWrites 11104 (by decide)
  have output16 := scratchWrites 11112 (by decide)
  rw [header_decoded, trace_append, List.flatMap_append, Crypto.HMACSHA256.ARM64.save_code_events s 96#64
    aligned frameAligned saveWrites, enter_code s 96#64 aligned frameAligned saveWrites]
  simp only [List.append_assoc, List.append_cancel_left_eq]
  change s.mem.canWrite (s.regs.regs 0#5 + 11016#64) 8 = true at input0
  change s.mem.canWrite (s.regs.regs 0#5 + 11024#64) 8 = true at input8
  change s.mem.canWrite (s.regs.regs 0#5 + 11032#64) 8 = true at input16
  change s.mem.canWrite (s.regs.regs 0#5 + 11096#64) 8 = true at output0
  change s.mem.canWrite (s.regs.regs 0#5 + 11104#64) 8 = true at output8
  change s.mem.canWrite (s.regs.regs 0#5 + 11112#64) 8 = true at output16
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, headerBody,
    mov, imm, add, store, enteredState, frameMem, byteListStores, maskInput, maskOutput,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide, execStr,
    checkRegSPAligned, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, evalAddSub, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.writeSized, MemWidth.bytes, addWithCarry64_add,
    Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x28, Reg.x29,
    input0, input8, input16, output0, output8, output16, BitVec.add_assoc, canWrite_write64, writeWords_canWrite]

theorem prepare_header (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (saves : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (inputWrites : ∀ j : Fin 3, s.mem.canWrite
      (maskInput (s.readReg64 .x0) + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (outputWrites : ∀ j : Fin 3, s.mem.canWrite
      (maskOutput (s.readReg64 .x0) + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    runDecoded Fragment.prepareHeader.operations s = headerPrepared s := by
  have input0 : s.mem.canWrite (maskInput (s.readReg64 .x0)) 8 = true := by simpa using inputWrites 0
  have input8 : s.mem.canWrite (maskInput (s.readReg64 .x0) + 8#64) 8 = true := inputWrites 1
  have input16 : s.mem.canWrite (maskInput (s.readReg64 .x0) + 16#64) 8 = true := inputWrites 2
  have output0 : s.mem.canWrite (maskOutput (s.readReg64 .x0)) 8 = true := by simpa using outputWrites 0
  have output8 : s.mem.canWrite (maskOutput (s.readReg64 .x0) + 8#64) 8 = true := outputWrites 1
  have output16 : s.mem.canWrite (maskOutput (s.readReg64 .x0) + 16#64) 8 = true := outputWrites 2
  have decoder (a b : List Instr) (v : State) :
      runDecoded (a ++ b) v = runDecoded b (runDecoded a v) := by
    induction a generalizing v with
    | nil => rfl
    | cons i rest ih => exact ih _
  rw [header_decoded, decoder, enter_code s 96#64 aligned frameAligned saves]
  change runDecoded headerBody (enteredState s 96#64) = _
  change s.mem.canWrite (s.regs.regs 0#5 + 11016#64) 8 = true at input0
  have input8Simplified : s.mem.canWrite (s.regs.regs 0#5 + 11024#64) 8 = true := by
    simpa [State.readReg64, Reg.x0, RegFile.read, maskInput, maskOutput, BitVec.add_assoc] using input8
  have input16Simplified : s.mem.canWrite (s.regs.regs 0#5 + 11032#64) 8 = true := by
    simpa [State.readReg64, Reg.x0, RegFile.read, maskInput, maskOutput, BitVec.add_assoc] using input16
  have output0Simplified : s.mem.canWrite (s.regs.regs 0#5 + 11096#64) 8 = true := by
    simpa [State.readReg64, Reg.x0, RegFile.read, maskInput, maskOutput, BitVec.add_assoc] using output0
  have output8Simplified : s.mem.canWrite (s.regs.regs 0#5 + 11104#64) 8 = true := by
    simpa [State.readReg64, Reg.x0, RegFile.read, maskInput, maskOutput, BitVec.add_assoc] using output8
  have output16Simplified : s.mem.canWrite (s.regs.regs 0#5 + 11112#64) 8 = true := by
    simpa [State.readReg64, Reg.x0, RegFile.read, maskInput, maskOutput, BitVec.add_assoc] using output16
  simp (config := {decide := true}) [headerBody, mov, imm, add, store, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide,
    execStr, checkRegSPAligned, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, evalAddSub, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.writeSized, MemWidth.bytes,
    addWithCarry64_add, enteredState, headerPrepared, listHeader, maskInput, maskOutput, frameMem,
    Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x17, Reg.x18, Reg.x19, Reg.x20, Reg.x21, Reg.x28, Reg.x29,
    input0, input8Simplified, input16Simplified, output0Simplified, output8Simplified, output16Simplified, BitVec.add_assoc,
    canWrite_write64, writeWords_canWrite]
  funext register
  by_cases tmp : register = 17#5 <;> by_cases input : register = 20#5 <;> simp [tmp, input]

def maskPrepared (s : State) : State :=
  let slot := s.readReg64 .x19
  let args := (((s.writeReg64 .x0 slot).writeReg64 .x1 (slot + 72#64))
    |>.writeReg64 .x2 (s.readReg64 .x20)).writeReg64 .x3 (s.readReg64 .x21)
  args.setPC (s.pc + 16#64)

theorem prepare_mask (s : State) :
    runDecoded Fragment.prepareMask.operations s = maskPrepared s := by
  have decoded : Fragment.prepareMask.operations =
      [mov .x0 .x19, add .x1 .x19 72, mov .x2 .x20, mov .x3 .x21] := by decide +kernel
  rw [decoded]
  simp (config := {decide := true}) [maskPrepared, mov, add, runDecoded, execInstWithSvc,
    execAddSubImm, execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read,
    RegFile.write, addWithCarry64_add, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x19, Reg.x20, Reg.x21,
    BitVec.add_assoc]

def ivPrepared (s : State) : State :=
  let packet := packetList (s.readReg64 .x28)
  let slot := s.readReg64 .x19
  let regs := ((s.writeReg64 .x22 packet).writeReg64 .x9 63#64).writeReg64 .x17 24#64
  let args := ((regs.writeReg64 .x0 (packet + 24#64)).writeReg64 .x1 (slot + 72#64)).writeReg64 .x2 16#64
  (args.setMem (listHeader s.mem packet 1304#64 63#64)).setPC (s.pc + 44#64)

theorem iv_accesses (s : State)
    (writes : ∀ i : Fin 3, s.mem.canWrite
      (packetList (s.readReg64 .x28) + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (decodedEvents Fragment.prepareIV.operations s).flatMap (·.accesses) =
    byteListStores (packetList (s.readReg64 .x28)) := by
  have decoded : Fragment.prepareIV.operations =
      [imm .x22 6776, .addSubShift .W64 .ADD .x22 .x28 .x22 .LSL 0, imm .x9 63,
       store .x9 .x22 16, imm .x17 1304, store .x17 .x22 0, imm .x17 24, store .x17 .x22 8,
       add .x0 .x22 24, add .x1 .x19 72, imm .x2 16] := by decide +kernel
  have h0 : s.mem.canWrite (s.regs.regs 28#5 + 6776#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read] using writes 0
  have h8 : s.mem.canWrite (s.regs.regs 28#5 + 6784#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read, BitVec.add_assoc] using writes 1
  have h16 : s.mem.canWrite (s.regs.regs 28#5 + 6792#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read, BitVec.add_assoc] using writes 2
  rw [decoded]
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, byteListStores,
    packetList, imm, add, store, execInstWithSvc, execAddSubImm, execAddSubShift, execMoveWide, execStr,
    checkRegSPAligned, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.writeSized, MemWidth.bytes, addWithCarry64_add,
    Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x17, Reg.x19, Reg.x22, Reg.x28,
    h0, h8, h16, BitVec.add_assoc, canWrite_write64]

theorem prepare_iv (s : State)
    (writes : ∀ i : Fin 3, s.mem.canWrite
      (packetList (s.readReg64 .x28) + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded Fragment.prepareIV.operations s = ivPrepared s := by
  have decoded : Fragment.prepareIV.operations =
      [imm .x22 6776, .addSubShift .W64 .ADD .x22 .x28 .x22 .LSL 0, imm .x9 63,
       store .x9 .x22 16, imm .x17 1304, store .x17 .x22 0, imm .x17 24, store .x17 .x22 8,
       add .x0 .x22 24, add .x1 .x19 72, imm .x2 16] := by decide +kernel
  have h0 : s.mem.canWrite (s.regs.regs 28#5 + 6776#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read] using writes 0
  have h8 : s.mem.canWrite (s.regs.regs 28#5 + 6784#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read, BitVec.add_assoc] using writes 1
  have h16 : s.mem.canWrite (s.regs.regs 28#5 + 6792#64) 8 = true := by
    simpa [packetList, State.readReg64, Reg.x28, RegFile.read, BitVec.add_assoc] using writes 2
  rw [decoded]
  simp (config := {decide := true}) [ivPrepared, listHeader, packetList, imm, add, store, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, execMoveWide, execStr, checkRegSPAligned,
    checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.writeSized, MemWidth.bytes,
    addWithCarry64_add, Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x17, Reg.x19, Reg.x22, Reg.x28,
    h0, h8, h16, BitVec.add_assoc, canWrite_write64]
  funext register
  by_cases tmp : register = 17#5 <;> by_cases packet : register = 22#5 <;> simp [tmp, packet]

def maskedPrepared (s : State) : State :=
  let args := (s.writeReg64 .x1 (s.readReg64 .x21 + 24#64)).writeReg64 .x2 47#64
  args.setPC (s.pc + 8#64)

theorem prepare_masked (s : State) :
    runDecoded Fragment.prepareMasked.operations s = maskedPrepared s := by
  have decoded : Fragment.prepareMasked.operations = [add .x1 .x21 24, imm .x2 47] := by decide +kernel
  rw [decoded]
  simp (config := {decide := true}) [maskedPrepared, add, imm, runDecoded, execInstWithSvc,
    execAddSubImm, execMoveWide, evalAddSub, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add,
    Reg.x1, Reg.x2, Reg.x21, BitVec.add_assoc]

def sendPrepared (s : State) : State :=
  let args := (s.writeReg64 .x0 (s.readReg64 .x28)).writeReg64 .x1 (s.readReg64 .x19 + 32#64)
  args.setPC (s.pc + 8#64)

theorem prepare_send (s : State) :
    runDecoded Fragment.prepareSend.operations s = sendPrepared s := by
  have decoded : Fragment.prepareSend.operations = [mov .x0 .x28, add .x1 .x19 32] := by decide +kernel
  rw [decoded]
  simp (config := {decide := true}) [sendPrepared, mov, add, runDecoded, execInstWithSvc,
    execAddSubImm, execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read,
    RegFile.write, addWithCarry64_add, Reg.x0, Reg.x1, Reg.x19, Reg.x28, BitVec.add_assoc]

end Discv5.SendWhoareyou.ARM64
