import ImportedProofs.Secp256k1Verify.ARM64.Reject

namespace Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 12000

open Arm64 (State Instr Reg)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt run_append)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)

def loadBE (source : Reg) : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset source 0),
   .ldp .W64 false .x10 .x9 (.Offset source 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def testZero : List Instr :=
  [.logicalShift .W64 .ORR .x13 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x14 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x13 .x13 .x14 .LSL 0]

def loadR : List Instr := [movz .x23 0] ++ loadBE .x21 ++ testZero

def zeroR : Instr := .cbz .W64 false .x13 0x28c

theorem loadR_checked : checkStraightLine image 0x44 loadR = true := by decide +kernel
theorem zeroR_checked : Crypto.Poly1305.ARM64.decodeAt image 0x6c = some zeroR := by decide +kernel

structure FourWords (s : State) (p : Word) : Prop where
  w0 : s.mem.canRead p 8 = true
  w1 : s.mem.canRead (p + 8#64) 8 = true
  w2 : s.mem.canRead (p + 16#64) 8 = true
  w3 : s.mem.canRead (p + 24#64) 8 = true

open Arm64 in
theorem load_be_effect (s : State) (source : Reg) (sourceOk : source = .x15 ∨ source = .x20 ∨ source = .x21)
    (permissions : FourWords s (s.readReg64 source)) :
    let p := s.readReg64 source
    let t := runDecoded (loadBE source) s
    t.readReg64 .x9 = rev64 (s.mem.read64 (p + 24#64)) ∧
    t.readReg64 .x10 = rev64 (s.mem.read64 (p + 16#64)) ∧
    t.readReg64 .x11 = rev64 (s.mem.read64 (p + 8#64)) ∧
    t.readReg64 .x12 = rev64 (s.mem.read64 p) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  obtain ⟨r0, r1, r2, r3⟩ := permissions
  rcases sourceOk with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [State.readReg64, RegFile.read] at r0 r1 r2 r3 <;>
  simp (config := {decide := true}) [loadBE, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    State.advancePC, RegFile.write, RegFile.read, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Reg.x15, Reg.x20, Reg.x21, r0, r1, r2, r3, BitVec.add_assoc]

def loadedLimbs (s : State) : Crypto.P256.ModAdd.Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def anyLimb (w : Crypto.P256.ModAdd.Words) : Word :=
  (w.low ||| w.midLow) ||| (w.midHigh ||| w.high)

theorem anyLimb_zero (w : Crypto.P256.ModAdd.Words) :
    anyLimb w = 0#64 ↔ w = ⟨0#64, 0#64, 0#64, 0#64⟩ := by
  cases w
  simp only [anyLimb, BitVec.or_eq_zero_iff, Crypto.P256.ModAdd.Words.mk.injEq, and_assoc]

structure LoadR (s t : State) : Prop where
  limbs : loadedLimbs t = digestWords s.mem (s.readReg64 .x21)
  flag : t.readReg64 .x13 = anyLimb (loadedLimbs t)
  result : t.readReg64 .x23 = 0#64
  output : t.readReg64 .x22 = s.readReg64 .x22
  order : t.readReg64 .x26 = s.readReg64 .x26
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  pc : t.pc = s.pc + 40#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

open Arm64 in
set_option maxHeartbeats 5000000 in
theorem load_r_effect (s : State) (permissions : FourWords s (s.readReg64 .x21)) :
    LoadR s (runDecoded loadR s) := by
  obtain ⟨r0, r1, r2, r3⟩ := permissions
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at r0 r1 r2 r3
  constructor <;>
    simp (config := {decide := true}) [loadR, loadBE, testZero, movz, runDecoded, execInstWithSvc,
      execLdp, execDataProc1, execMoveWide, State.writeReg, State.readReg, State.readReg64,
      State.writeReg64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      MemWidth.bytes, Memory.readSized, State.advancePC, RegFile.write, RegFile.read, Reg.x9,
      Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x21, Reg.x23,
      r0, r1, r2, r3, BitVec.add_assoc, evalLogical, shiftVal, shift64, loadedLimbs, anyLimb,
      Crypto.Kzg.FrFromDigest.digestWords, reverse_load_word]

theorem zero_r_step (s : State) :
    execute zeroR s =
      if s.readReg64 .x13 = 0#64 then s.setPC (s.pc + 0x28c#64) else s.advancePC := by
  simp [zeroR, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

theorem zeroR_pure : PureOperation zeroR where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [zero_r_step]; split <;> rfl
  projects := by
    intro s
    rw [zero_r_step, zero_r_step, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [zero_r_step]; split <;> rfl

theorem zeroR_replay {base : Word} {s : State}
    (pc : s.pc = base + 0x6c#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation zeroR s] (execute zeroR s) := by
  apply one_step (.pure zeroR_pure) zeroR_checked (by decide) pc loaded live
  rw [zero_r_step]
  split <;> exact live

end Discv5.Imported.Secp256k1Verify.ARM64
