import ImportedProofs.Discv5ReseedARM64.Image

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

def writeHeaderField (value : BitVec 16) (offset : Word) : List Instr :=
  [.moveWide .W64 .MOVZ .x9 value 0, .str .X64 .x9 (.Offset .sp offset)]

theorem write_header_field (s : State) (value : BitVec 16) (offset : Word)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + offset) 8 = true) :
    runDecoded (writeHeaderField value offset) s =
      (s.writeReg64 .x9 (value.zeroExtend 64)).advancePC.advancePC.setMem
        (s.mem.write64 (s.sp + offset) (value.zeroExtend 64)) := by
  simp (config := { decide := true }) [writeHeaderField, runDecoded, execInstWithSvc, execMoveWide, execStr,
    State.writeReg, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, aligned, writable]

def copyPair (source : BitVec 5) (sourceOffset destOffset : Word) : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset (.gpr source) sourceOffset),
    .stp .W64 .x9 .x10 (.Offset .sp destOffset)]

theorem copy_pair (s : State) (source : BitVec 5) (sourceOffset destOffset : Word)
    (aligned : s.spAligned = true)
    (read0 : s.mem.canRead (s.readReg64 (.gpr source) + sourceOffset) 8 = true)
    (read1 : s.mem.canRead (s.readReg64 (.gpr source) + sourceOffset + 8#64) 8 = true)
    (write0 : s.mem.canWrite (s.sp + destOffset) 8 = true)
    (write1 : s.mem.canWrite (s.sp + destOffset + 8#64) 8 = true) :
    let v0 := s.mem.read64 (s.readReg64 (.gpr source) + sourceOffset)
    let v1 := s.mem.read64 (s.readReg64 (.gpr source) + sourceOffset + 8#64)
    runDecoded (copyPair source sourceOffset destOffset) s =
      ((s.writeReg64 .x9 v0).writeReg64 .x10 v1).advancePC.advancePC.setMem
        ((s.mem.write64 (s.sp + destOffset) v0).write64 (s.sp + destOffset + 8#64) v1) := by
  rw [BitVec.add_assoc] at read1 write1
  simp (config := { decide := true }) [copyPair, runDecoded, execInstWithSvc, execLdp, execStp,
    State.writeReg, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, Memory.writeSized,
    aligned, read0, read1, write0, write1, BitVec.add_assoc]

theorem read64_byte (mem : Memory) (address : Word) (i : Fin 8) :
    (mem.read64 address).extractLsb' (8 * i.val) 8 =
      mem.read8 (address + BitVec.ofNat 64 i.val) := by
  rcases i with ⟨index, hi⟩
  interval_cases index <;> simp [Memory.read64] <;>
    first
    | generalize (mem.read8 (address + 1#64)) = b; bv_decide
    | generalize (mem.read8 (address + 2#64)) = b; bv_decide
    | generalize (mem.read8 (address + 3#64)) = b; bv_decide
    | generalize (mem.read8 (address + 4#64)) = b; bv_decide
    | generalize (mem.read8 (address + 5#64)) = b; bv_decide
    | generalize (mem.read8 (address + 6#64)) = b; bv_decide
    | generalize (mem.read8 (address + 7#64)) = b; bv_decide

end Discv5.Reseed.ARM64
