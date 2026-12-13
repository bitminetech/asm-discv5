import ImportedProofs.Secp256k1PointAffine.ARM64.Replay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state run_append)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov movz)

def localStack (s : Arm64.State) := s.sp - 160#64
def oneAddress (s : Arm64.State) := localStack s + 32#64
def oneWords : Crypto.P256.ModAdd.Words := ⟨1, 0, 0, 0⟩

def setup : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 64 false, mov .x19 .x0, mov .x20 .x1,
   .adr false .x28 0x5a0, address .x13 .sp 32, movz .x9 1,
   .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16),
   address .x0 .sp 0, address .x1 .x20 64, .adr false .x2 0x6d4, mov .x3 .x28]

def entryState (s : Arm64.State) := runDecoded entry s

structure EntryGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  one : ∀ i : Fin 4, s.mem.canWrite (oneAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Entered (s t : Arm64.State) : Prop where
  stack : t.sp = localStack s
  status : t.status = s.status
  pc : t.pc = s.pc + 76#64
  xy : t.readReg64 .x19 = s.readReg64 .x0
  point : t.readReg64 .x20 = s.readReg64 .x1
  table : t.readReg64 .x28 = s.pc + BitVec.ofNat 64 modulusOffset
  destination : t.readReg64 .x0 = localStack s
  z : t.readReg64 .x1 = s.readReg64 .x1 + 64#64
  exponent : t.readReg64 .x2 = s.pc + BitVec.ofNat 64 exponentOffset
  modulus : t.readReg64 .x3 = s.pc + BitVec.ofNat 64 modulusOffset
  memory : t.mem = writeLimbs (frameMem s 96#64) (oneAddress s) oneWords

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem entry_effect (s : Arm64.State) (grants : EntryGrants s) : Entered s (entryState s) := by
  have opened : entryState s = runDecoded setup (enteredState s 96) := by
    unfold entryState
    rw [show entry = saveCode 96 ++ setup from rfl, run_append]
    exact congrArg (runDecoded setup) (enter_code s 96#64 grants.aligned grants.frameAligned grants.saved)
  rw [opened]
  have w0 : (frameMem s 96#64).canWrite (localStack s + 32#64) 8 = true := by
    simpa [frameMem, oneAddress] using grants.one 0
  have w1 : (frameMem s 96#64).canWrite (localStack s + 40#64) 8 = true := by
    simpa [frameMem, oneAddress, BitVec.add_assoc] using grants.one 1
  have w2 : (frameMem s 96#64).canWrite (localStack s + 48#64) 8 = true := by
    simpa [frameMem, oneAddress, BitVec.add_assoc] using grants.one 2
  have w3 : (frameMem s 96#64).canWrite (localStack s + 56#64) 8 = true := by
    simpa [frameMem, oneAddress, BitVec.add_assoc] using grants.one 3
  have subtract : (Arm64.AddWithCarry64 (s.sp - 96#64) (18446744073709551551#64) true).1 = localStack s := by
    rw [show (18446744073709551551#64 : Word) = ~~~(64#64) by decide, addWithCarry64_sub, BitVec.sub_sub]
    rfl
  constructor <;>
    simp (config := {decide := true}) [setup, enteredState, mov, movz, address, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execMoveWide,
      Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, addWithCarry64_add,
      subtract, oneAddress, oneWords, w0, w1, w2, w3, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
      Arm64.Reg.x9, Arm64.Reg.x13, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x28,
      writeLimbs, Crypto.P256.ModAdd.ARM64.wordAt, Crypto.HMACSHA256.ARM64.writeWords, modulusOffset, exponentOffset, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PointAffine.ARM64
