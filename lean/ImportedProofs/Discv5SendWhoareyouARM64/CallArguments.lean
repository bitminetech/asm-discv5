import ImportedProofs.Discv5SendWhoareyouARM64.Buffers

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (destination source size kept continuation)
open Crypto.HMACSHA256.ARM64 (enteredState)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem copy_kept (s out : State) (abi : kept out = kept s) {r : BitVec 5}
    (outside : 4 ≤ r.toNat) : out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have separate : ¬ (r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  have reg := congrArg (fun q : State => q.readReg64 (.gpr r)) abi
  simpa [kept, State.readReg64, RegFile.read, separate] using reg

theorem header_args (s : State) (target : Address) :
    let c := called (headerPrepared s) target
    c.pc = target ∧ c.status = s.status ∧ c.sp = s.sp - 96#64 ∧
    continuation c = s.pc + 108#64 ∧
    destination c = maskInput (s.readReg64 .x0) + 24#64 ∧
    source c = s.readReg64 .x1 + 88#64 ∧ size c = 47 ∧
    c.readReg64 .x19 = s.readReg64 .x1 ∧
    c.readReg64 .x20 = maskInput (s.readReg64 .x0) ∧
    c.readReg64 .x21 = maskOutput (s.readReg64 .x0) ∧
    c.readReg64 .x28 = s.readReg64 .x0 := by
  simp (config := { decide := true }) [called, headerPrepared, enteredState, destination, source, size,
    continuation, State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read,
    RegFile.write, BitVec.add_assoc]

theorem mask_args (s : State) (target : Address) :
    let c := called (maskPrepared s) target
    c.pc = target ∧ c.status = s.status ∧ c.sp = s.sp ∧ c.mem = s.mem ∧ continuation c = s.pc + 20#64 ∧
    c.readReg64 .x0 = s.readReg64 .x19 ∧ c.readReg64 .x1 = s.readReg64 .x19 + 72#64 ∧
    c.readReg64 .x2 = s.readReg64 .x20 ∧ c.readReg64 .x3 = s.readReg64 .x21 := by
  simp (config := { decide := true }) [called, maskPrepared, continuation, State.readReg64,
    State.writeReg64, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem iv_args (s : State) (target : Address) :
    let c := called (ivPrepared s) target
    c.pc = target ∧ c.status = s.status ∧ c.sp = s.sp ∧ continuation c = s.pc + 48#64 ∧
    destination c = packetList (s.readReg64 .x28) + 24#64 ∧
    source c = s.readReg64 .x19 + 72#64 ∧ size c = 16 ∧
    c.mem = listHeader s.mem (packetList (s.readReg64 .x28)) 1304#64 63#64 ∧
    c.readReg64 .x19 = s.readReg64 .x19 ∧
    c.readReg64 .x20 = s.readReg64 .x20 ∧ c.readReg64 .x21 = s.readReg64 .x21 ∧
    c.readReg64 .x22 = packetList (s.readReg64 .x28) ∧ c.readReg64 .x28 = s.readReg64 .x28 := by
  simp (config := { decide := true }) [called, ivPrepared, destination, source, size, continuation,
    State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write,
    BitVec.add_assoc]

theorem masked_args (s : State) (target : Address) :
    let c := called (maskedPrepared s) target
    c.pc = target ∧ c.status = s.status ∧ c.sp = s.sp ∧ c.mem = s.mem ∧ continuation c = s.pc + 12#64 ∧
    destination c = destination s ∧ source c = s.readReg64 .x21 + 24#64 ∧ size c = 47 ∧
    c.readReg64 .x19 = s.readReg64 .x19 ∧
    c.readReg64 .x21 = s.readReg64 .x21 ∧
    c.readReg64 .x22 = s.readReg64 .x22 ∧ c.readReg64 .x28 = s.readReg64 .x28 := by
  simp (config := { decide := true }) [called, maskedPrepared, destination, source, size, continuation,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem enqueue_args (s : State) (target : Address) :
    let c := called (sendPrepared s) target
    c.pc = target ∧ c.status = s.status ∧ c.sp = s.sp ∧ c.mem = s.mem ∧ continuation c = s.pc + 12#64 ∧
    c.readReg64 .x0 = s.readReg64 .x28 ∧ c.readReg64 .x1 = s.readReg64 .x19 + 32#64 := by
  simp (config := { decide := true }) [called, sendPrepared, continuation, State.readReg64,
    State.writeReg64, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]

end Discv5.SendWhoareyou.ARM64
