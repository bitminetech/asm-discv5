import ImportedProofs.Secp256k1Verify.ARM64.Replay
import ImportedProofs.Secp256k1Verify.Scalar

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

attribute [local irreducible] runDecoded
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint readGrant_slice writeGrant_slice)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


def stack (s : State) : Region := stackRegion s.sp 1856
def input (s : State) : Region := ⟨s.readReg64 .x0, 33⟩
def hash (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def signature (s : State) : Region := ⟨s.readReg64 .x2, 64⟩
def output (s : State) : Region := ⟨s.readReg64 .x3, 8⟩
def linked (s : State) : Region := ⟨s.pc, 0x1418⟩

abbrev LiftImage (s : State) := Secp256k1LiftX.ARM64.linkedRegion (s.pc + 0x320#64)
abbrev LiftSlot := Secp256k1LiftX.ARM64.LimbSlot

open Secp256k1LiftX (prime sqrtExponent)
open Crypto.P256.ModPow (encodeMont)

structure Entry (s : State) : Prop where
  live : s.status = .Running
  code : ∀ routine, (images s.pc routine).CodeLoaded s.mem
  stackSize : 1856 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  codeAlignment : s.pc.toNat % 8 = 0
  stackGrant : Writable s.mem (stack s)
  inputGrant : Readable s.mem (input s)
  hashGrant : Readable s.mem (hash s)
  signatureGrant : Readable s.mem (signature s)
  continuationAligned : (s.readReg64 .lr).toNat % 4 = 0
  continuationOutside : ¬(linked s).Contains (s.readReg64 .lr)
  outputGrant : Writable s.mem (output s)
  imageGrant : Readable s.mem (linked s)
  stackInput : (stack s).Disjoint (input s)
  stackHash : (stack s).Disjoint (hash s)
  stackSignature : (stack s).Disjoint (signature s)
  stackOutput : (stack s).Disjoint (output s)
  stackCode : (stack s).Disjoint (linked s)
  outputInput : (output s).Disjoint (input s)
  outputHash : (output s).Disjoint (hash s)
  outputSignature : (output s).Disjoint (signature s)
  outputCode : (output s).Disjoint (linked s)
  modulus : (readLimbs s.mem ((LiftImage s).base + 0xf28#64)).value = prime
  inverse : s.mem.read64 ((LiftImage s).base + 0xf48#64) = 0xd838091dd2253531#64
  one : (readLimbs s.mem ((LiftImage s).base + 0xf50#64)).value = encodeMont prime 1
  r2 : (readLimbs s.mem ((LiftImage s).base + 0xf70#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs s.mem ((LiftImage s).base + 0x1058#64)).value = 0x700001ab7
  exponent : (readLimbs s.mem ((LiftImage s).base + 0x1098#64)).value = sqrtExponent
  orderValue : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderRecordOffset)).value = order
  orderInverse : s.mem.read64 (s.pc + BitVec.ofNat 64 (orderRecordOffset + 32)) =
    BitVec.ofNat 64 montgomeryWord
  orderOne : (readLimbs s.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 40))).value =
    encodeMont order 1
  orderR2 : (readLimbs s.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 72))).value =
    montgomeryR2
  inverseExponent : (readLimbs s.mem (s.pc + BitVec.ofNat 64 inverseExponentOffset)).value = order - 2
  lowS : (readLimbs s.mem (s.pc + BitVec.ofNat 64 halfOrderOffset)).value = halfOrder

theorem lift_image (s : State) : LiftImage s = regionSlice (linked s) 0x320 0x10b8 := rfl

theorem Entry.saveAccess {s : State} (h : Entry s) : Secp256k1LiftX.ARM64.SaveAccess s := by
  have save : stackRegion s.sp 96 = regionSlice (stack s) 1760 96 := by
    exact (stackRegion_slice s.sp 1856 1760 96 (by decide)).symm
  have frame := stackRegion_aligned s.sp 96 h.stackAligned (by decide) (by have := h.stackSize; omega)
  refine ⟨beq_iff_eq.mpr (mask_aligned _ h.stackAligned), mask_aligned _ frame, ?_⟩
  intro i
  have region := stackRegion_valid s.sp 96 (by have := h.stackSize; omega)
  exact caller_region_write s.mem (stackRegion s.sp 96) region (fun p ph =>
    h.stackGrant.writes p (regionSlice_inside _ 1760 96 h.stackGrant.toReadable.valid (by change 1760 + 96 ≤ 1856; decide) p (save ▸ ph)))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

def liftState (s : State) : State := execute liftCall (runDecoded entryCode s)

structure LiftRegisters (s : State) : Prop where
  pc : (liftState s).pc = s.pc + 0x320#64
  lr : (liftState s).readReg64 .lr = s.pc + 0x40#64
  stack : (liftState s).sp = s.sp - 928#64
  input : (liftState s).readReg64 .x1 = s.readReg64 .x0
  output : (liftState s).readReg64 .x0 = (liftState s).sp
  hashPtr : (liftState s).readReg64 .x20 = s.readReg64 .x1
  signaturePtr : (liftState s).readReg64 .x21 = s.readReg64 .x2
  orderPtr : (liftState s).readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  destination : (liftState s).readReg64 .x22 = s.readReg64 .x3
  memory : (liftState s).mem = frameMem s 96#64
  live : (liftState s).status = .Running

private theorem lift_branch (u : State) :
    let v := execute liftCall u
    v.pc = u.pc + 0x2e4#64 ∧ v.readReg64 .lr = u.pc + 4#64 ∧ v.sp = u.sp ∧
    v.readReg64 .x1 = u.readReg64 .x1 ∧ v.readReg64 .x0 = u.readReg64 .x0 ∧
    v.readReg64 .x20 = u.readReg64 .x20 ∧ v.readReg64 .x21 = u.readReg64 .x21 ∧
    v.readReg64 .x26 = u.readReg64 .x26 ∧
    v.readReg64 .x22 = u.readReg64 .x22 ∧ v.mem = u.mem ∧ v.status = u.status := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Entry.liftRegisters {s : State} (h : Entry s) : LiftRegisters s := by
  have opened := open_frame s h.saveAccess
  let u := runDecoded entryCode s
  obtain ⟨jumpPC, jumpLR, jumpSP, jumpX1, jumpX0, jumpHash, jumpSignature, jumpOrder, jumpOutput, jumpMemory, jumpLive⟩ := lift_branch u
  change (liftState s).pc = u.pc + 0x2e4#64 at jumpPC
  change (liftState s).readReg64 .lr = u.pc + 4#64 at jumpLR
  refine ⟨?_, ?_, jumpSP.trans opened.stack, jumpX1.trans opened.publicKey,
    (jumpX0.trans opened.childOutput).trans jumpSP.symm,
    jumpHash.trans opened.hashPtr, jumpSignature.trans opened.signaturePtr,
    jumpOrder.trans opened.orderPtr, jumpOutput.trans opened.outputPtr,
    jumpMemory.trans opened.memory, jumpLive.trans (opened.live.trans h.live)⟩
  · rw [jumpPC, show u.pc = s.pc + 0x3c#64 from opened.pc, BitVec.add_assoc]
    rfl
  · rw [jumpLR, show u.pc = s.pc + 0x3c#64 from opened.pc, BitVec.add_assoc]
    rfl

theorem Entry.liftReplay {s : State} (h : Entry s) :
    LinkedExecution (images s.pc) s
      (decodedEvents entryCode s ++ [instructionObservation liftCall (runDecoded entryCode s)])
      (liftState s) := by
  have opened := open_frame s h.saveAccess
  have live : (runDecoded entryCode s).status = .Running := opened.live.trans h.live
  have loaded := h.code .verify
  have atEntry : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  have before := fragment (base := s.pc) (s := s) entry_checked atEntry loaded live
  have decoded : Crypto.Poly1305.ARM64.decodeAt image 0x3c = some liftCall := lift_call_checked
  have call := one_step (base := s.pc) (s := runDecoded entryCode s) (offset := 0x3c)
    (.call 0x2e4#64) decoded (by decide) opened.pc (before.keeps_code loaded) live h.liftRegisters.live
  exact before.append call

end Discv5.Imported.Secp256k1Verify.ARM64
