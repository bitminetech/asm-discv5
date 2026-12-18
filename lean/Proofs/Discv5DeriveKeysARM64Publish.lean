import Proofs.Discv5DeriveKeysARM64Metadata
import Proofs.Discv5DeriveKeysStream

namespace Discv5.DeriveKeys.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

structure Published (s t : State) : Prop where
  pc : t.pc = s.pc + 24#64
  stack : t.sp = s.sp
  memory : t.mem = publish s.mem (work s) (s.readReg64 .x23)
  code : t.readReg64 .x0 = 0
  live : t.status = s.status

set_option maxHeartbeats 5500000 in
set_option linter.unusedSimpArgs false in
theorem publish_effect (s : State) (read : ReadBlock s.mem (s.sp + 720#64))
    (write : WriteBlock s.mem (s.readReg64 .x23))
    (away : OutputAway (work s) (s.readReg64 .x23)) :
    Published s (runDecoded publishCode s) := by
  obtain ⟨a, b, c, d⟩ := read
  obtain ⟨w, x, y, z⟩ := write
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at b c d
  simp (config := {decide := true}) [State.readReg64, Reg.x23, RegFile.read] at w x y z
  have c' := canRead_write64 s.mem (s.regs.regs 23#5) (s.mem.read64 (s.sp + 720#64)) _ _ c
  have d' := canRead_write64 s.mem (s.regs.regs 23#5) (s.mem.read64 (s.sp + 720#64)) _ _ d
  have r2 := canRead_write64 _ (s.regs.regs 23#5 + 8#64) (s.mem.read64 (s.sp + 728#64)) _ _ c'
  have r3 := canRead_write64 _ (s.regs.regs 23#5 + 8#64) (s.mem.read64 (s.sp + 728#64)) _ _ d'
  have copy := transferPairs_eq s.mem away
  simp (config := {decide := true}) [State.readReg64, Reg.x23, RegFile.read, work] at copy
  constructor <;> simp (config := {decide := true})
    [publishCode, address, literal, runDecoded, execInstWithSvc, execMoveWide,
      execAddSubImm, evalAddSub, execStp, execLdp, Memory.readSized, Memory.writeSized,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.spAligned,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x23,
      BitVec.add_assoc, addWithCarry64_add, w, x, y, z, a, b, r2, r3,
      work, ← copy, transferPairs]

end Discv5.DeriveKeys.ARM64
