import ImportedProofs.Discv5HashARM64.Prepare

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.Keccak256.ARM64 (runRoundCode)

def epilogue : List Instr :=
  [.addSubImm .W64 .ADD .sp .sp 336 false,
   .ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96),
   .ret .lr]

theorem epilogue_decoded (calls : CallWords) :
    ((words calls).drop 25).map decode = epilogue.map some := by
  exact (show [decode 0x910543ff, decode 0xa94573fb, decode 0xa9446bf9, decode 0xa94363f7,
    decode 0xa9425bf5, decode 0xa94153f3, decode 0xa8c67bfd, decode 0xd65f03c0] =
    epilogue.map some from by decide +kernel)

def reload (s : State) : State :=
  let p := s.sp + 336#64
  let w (off : Address) := s.mem.read64 (p + off)
  let r := (s.writeReg64 .x27 (w 80)).writeReg64 .x28 (w 88)
  let r := (r.writeReg64 .x25 (w 64)).writeReg64 .x26 (w 72)
  let r := (r.writeReg64 .x23 (w 48)).writeReg64 .x24 (w 56)
  let r := (r.writeReg64 .x21 (w 32)).writeReg64 .x22 (w 40)
  let r := (r.writeReg64 .x19 (w 16)).writeReg64 .x20 (w 24)
  let r := (r.writeReg64 .x29 (w 0)).writeReg64 .lr (w 8)
  (r.writeReg64 .sp (p + 96#64)).setPC (w 8)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
theorem epilogue_prefix_effect (s : State)
    (aligned : ({s with sp := s.sp + 336#64} : State).spAligned = true)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (336 + 8*i)) 8 = true) :
    runRoundCode (epilogue.take 7) s = (reload s).setPC (s.pc + 28#64) := by
  change ((s.sp + 336#64) &&& 15#64 == 0#64) = true at aligned
  have rd0 : s.mem.canRead (s.sp + 336#64) 8 = true := readable 0 (by decide)
  have rd1 : s.mem.canRead (s.sp + 344#64) 8 = true := readable 1 (by decide)
  have rd2 : s.mem.canRead (s.sp + 352#64) 8 = true := readable 2 (by decide)
  have rd3 : s.mem.canRead (s.sp + 360#64) 8 = true := readable 3 (by decide)
  have rd4 : s.mem.canRead (s.sp + 368#64) 8 = true := readable 4 (by decide)
  have rd5 : s.mem.canRead (s.sp + 376#64) 8 = true := readable 5 (by decide)
  have rd6 : s.mem.canRead (s.sp + 384#64) 8 = true := readable 6 (by decide)
  have rd7 : s.mem.canRead (s.sp + 392#64) 8 = true := readable 7 (by decide)
  have rd8 : s.mem.canRead (s.sp + 400#64) 8 = true := readable 8 (by decide)
  have rd9 : s.mem.canRead (s.sp + 408#64) 8 = true := readable 9 (by decide)
  have rd10 : s.mem.canRead (s.sp + 416#64) 8 = true := readable 10 (by decide)
  have rd11 : s.mem.canRead (s.sp + 424#64) 8 = true := readable 11 (by decide)
  simp (config := { decide := true }) [epilogue, reload, runRoundCode, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdp, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setMem, Arm64.Memory.readSized,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
    Arm64.Reg.x28, addWithCarry64_add, BitVec.add_assoc,
    aligned,rd0,rd1,rd2,rd3,rd4,rd5,rd6,rd7,rd8,rd9,rd10,rd11]

end Discv5.Hash.ARM64
