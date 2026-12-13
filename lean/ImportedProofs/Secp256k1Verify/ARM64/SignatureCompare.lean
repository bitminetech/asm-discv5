import ImportedProofs.Secp256k1Verify.ARM64.SignatureCode

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect compare_accept limbs modulusLimbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 12000

structure BoundLoaded (s t : State) (source : Reg) : Prop where
  words : modulusLimbs t = readLimbs s.mem (s.readReg64 source)
  scalar : loadedLimbs t = loadedLimbs s
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  order : t.readReg64 .x26 = s.readReg64 .x26
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem bound_loaded (s : State) (source : Reg) (reg : source = .x26 ∨ source = .x17)
    (access : FourWords s (s.readReg64 source)) :
    BoundLoaded s (runDecoded (loadBound source) s) source := by
  obtain ⟨r0, r1, r2, r3⟩ := access
  rcases reg with rfl | rfl <;>
    simp (config := {decide := true}) [State.readReg64, RegFile.read] at r0 r1 r2 r3 <;>
    constructor <;> simp (config := {decide := true}) [loadBound, runDecoded, execInstWithSvc,
      execLdp, State.writeReg, State.readReg, State.readReg64, State.writeReg64, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
      State.advancePC, RegFile.write, RegFile.read, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13,
      Reg.x14, Reg.x15, Reg.x16, Reg.x17, Reg.x22, Reg.x23, Reg.x26, r0, r1, r2, r3,
      BitVec.add_assoc, loadedLimbs, modulusLimbs, readLimbs]

structure ComparedR (s t : State) : Prop where
  accept : t.pstate.c = false ↔
    (loadedLimbs s).value < (readLimbs s.mem (s.readReg64 .x26)).value
  scalar : loadedLimbs t = loadedLimbs s
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  order : t.readReg64 .x26 = s.readReg64 .x26
  pc : t.pc = s.pc + 24#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

theorem compare_r_effect (s : State) (access : FourWords s (s.readReg64 .x26)) :
    ComparedR s (runDecoded compareR s) := by
  let mid := runDecoded (loadBound .x26) s
  have loaded : BoundLoaded s mid .x26 := bound_loaded s _ (.inl rfl) access
  have compare := compare_effect mid
  rw [compareR, run_append]
  change ComparedR s (runDecoded compareModulus mid)
  have read (reg : BitVec 5) : (runDecoded compareModulus mid).readReg64 (.gpr reg) = mid.readReg64 (.gpr reg) := by
    simp only [Arm64.State.readReg64, compare.registers]
  refine ⟨?_, ?_, (read 23).trans loaded.result, (read 22).trans loaded.output, (read 21).trans loaded.signature,
    (read 20).trans loaded.hash, (read 26).trans loaded.order, ?_,
    compare.memory.trans loaded.memory, compare.stack.trans loaded.stack, compare.status.trans loaded.live⟩
  · rw [compare_accept, ← show loadedLimbs mid = limbs mid from rfl, loaded.scalar, loaded.words]
  · unfold loadedLimbs
    have a : (runDecoded compareModulus mid).readReg64 .x9 = mid.readReg64 .x9 := read 9
    have b : (runDecoded compareModulus mid).readReg64 .x10 = mid.readReg64 .x10 := read 10
    have c : (runDecoded compareModulus mid).readReg64 .x11 = mid.readReg64 .x11 := read 11
    have d : (runDecoded compareModulus mid).readReg64 .x12 = mid.readReg64 .x12 := read 12
    rw [a, b, c, d]
    exact loaded.scalar
  · rw [compare.pc, loaded.pc, BitVec.add_assoc]
    rfl

private theorem carry_of_sub (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(Crypto.P256.ModAdd.subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).2

structure ComparedLowS (s t : State) : Prop where
  carry : t.pstate.c = !(subLimbs (modulusLimbs s) (loadedLimbs s)).2
  registers : t.regs = s.regs
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  pc : t.pc = s.pc + 16#64

open Arm64 in
theorem compare_low_s_effect (s : State) : ComparedLowS s (runDecoded compareLowS s) := by
  constructor <;> simp (config := {decide := true})
    [compareLowS, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, loadedLimbs, modulusLimbs,
      subLimbs, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
      carry_of_sub, State.readReg64, RegFile.read, State.setPState, State.advancePC, BitVec.add_assoc]

theorem compare_low_s_reject (s : State) :
    (runDecoded compareLowS s).pstate.c = false ↔ (modulusLimbs s).value < (loadedLimbs s).value := by
  rw [(compare_low_s_effect s).carry, Bool.not_eq_false', borrow_limbs]

end Discv5.Imported.Secp256k1Verify.ARM64
