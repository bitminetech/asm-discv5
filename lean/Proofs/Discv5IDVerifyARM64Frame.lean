import Proofs.AES128GCMAE.ARMContract
import Proofs.Discv5IDVerifyARM64Copy

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned stackRegion_slice
  regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside writeWords_canRead
  writeWords_canWrite)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

def stack (s : State) : Region := stackRegion s.sp 2144
def saved (s : State) : Region := stackRegion s.sp 96
def localFrame (s : State) : Region := stackRegion s.sp 288
def callerKey (s : State) : Region := ⟨s.readReg64 .x0, 33⟩
def callerChallenge (s : State) : Region := ⟨s.readReg64 .x1, 63⟩
def callerHeader (s : State) : Region := ⟨s.readReg64 .x2, 1064⟩
def callerDestination (s : State) : Region := ⟨s.readReg64 .x3, 32⟩
def output (s : State) : Region := ⟨s.readReg64 .x4, 8⟩
def domain (s : State) : Region := ⟨domainAddress s.pc, 27⟩
def copyCode (s : State) : Region := ⟨copyAddress s.pc, 48⟩
def wrapperCode (s : State) : Region := ⟨s.pc, 188⟩

def hashCodeRegion (s : State) : Region := ⟨hashAddress s.pc, 132⟩
def verifyImage (layout : LinkLayout) (s : State) : Region :=
  ⟨verifyAddress s.pc layout, 0x1418⟩

def callScope (layout : LinkLayout) (s : State) : Crypto.Baseline.BorrowScope where
  shared p := (wrapperCode s).Contains p ∨ (copyCode s).Contains p ∨ (hashCodeRegion s).Contains p ∨
    (callerImage (hashShaAddress layout s.pc)).Contains p ∨
    (Discv5.Hash.ARM64.keccakImage (hashKeccakAddress layout s.pc)).Contains p ∨
    (verifyImage layout s).Contains p ∨ (domain s).Contains p ∨
    (callerKey s).Contains p ∨ (callerChallenge s).Contains p ∨
    (callerHeader s).Contains p ∨ (callerDestination s).Contains p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

structure CallerEntry (layout : LinkLayout) (s : State) : Prop where
  running : s.status = .Running
  stackSize : 2144 ≤ s.sp.toNat
  alignment : s.sp.toNat % 16 = 0
  wrapper : (image layout s.pc).CodeLoaded s.mem
  copy : Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) s.mem
  stackGrant : Writable s.mem (stack s)
  keyGrant : Readable s.mem (callerKey s)
  challengeGrant : Readable s.mem (callerChallenge s)
  headerGrant : Readable s.mem (callerHeader s)
  destinationGrant : Readable s.mem (callerDestination s)
  outputGrant : Writable s.mem (output s)
  domainGrant : Readable s.mem (domain s)
  domainBytes : octets s.mem (domain s).base 27 = "discovery v5 identity proof".toUTF8.data.toList
  copyValid : (copyCode s).Valid
  keySeparate : (stack s).Disjoint (callerKey s)
  challengeSeparate : (stack s).Disjoint (callerChallenge s)
  headerSeparate : (stack s).Disjoint (callerHeader s)
  destinationSeparate : (stack s).Disjoint (callerDestination s)
  outputSeparate : (stack s).Disjoint (output s)
  domainSeparate : (stack s).Disjoint (domain s)
  copySeparate : (stack s).Disjoint (copyCode s)
  codeSeparate : (stack s).Disjoint (wrapperCode s)

theorem saved_inside {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    ∀ p, (saved s).Contains p → (stack s).Contains p := by
  have part : saved s = regionSlice (stack s) 2048 96 :=
    (stackRegion_slice s.sp 2144 2048 96 (by decide +kernel)).symm
  rw [part]
  exact regionSlice_inside _ _ _ entry.stackGrant.toReadable.valid (by change 2048 + 96 ≤ 2144; decide +kernel)

theorem CallerEntry.saveAccess {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    Secp256k1LiftX.ARM64.SaveAccess s := by
  have small : 96 ≤ s.sp.toNat := Nat.le_trans (by decide) entry.stackSize
  have frame := stackRegion_aligned s.sp 96 entry.alignment (by decide) small
  refine ⟨beq_iff_eq.mpr (mask_aligned _ entry.alignment), mask_aligned _ frame, ?_⟩
  intro i
  have bound : 8 * i.val + 8 ≤ 96 := by have := i.isLt; omega
  exact caller_region_write s.mem (saved s) (stackRegion_valid s.sp 96 small)
    (fun p hp => entry.stackGrant.writes p (saved_inside entry p hp)) _ _ bound

theorem CallerEntry.frameOutside {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    {p : BitVec 64} (outside : ¬ (saved s).Contains p) :
    (frameMem s 96).cells p = s.mem.cells p := by
  have valid := stackRegion_valid s.sp 96 (Nat.le_trans (by decide : 96 ≤ 2144) entry.stackSize)
  exact writeWords_outside s.mem _ _ 12 p (caller_outside_delta (saved s) valid p outside)

theorem CallerEntry.openedOutside {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    {p : BitVec 64} (outside : ¬ (stack s).Contains p) :
    (runDecoded entryCode s).mem.cells p = s.mem.cells p := by
  rw [(open_frame s entry.saveAccess).memory]
  exact entry.frameOutside (fun hp => outside (saved_inside entry p hp))

set_option maxRecDepth 12000 in
theorem CallerEntry.wrapperPreserved {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    {m : Memory} (outside : ∀ p, ¬ (stack s).Contains p → m.cells p = s.mem.cells p) :
    (image layout s.pc).CodeLoaded m := by
  apply Discv5.Hash.ARM64.native_image_preserved entry.wrapper
  obtain ⟨_, valid, _⟩ := codeLoaded_iff.mp entry.wrapper
  have size : (image layout s.pc).code.length = 188 := by cases layout <;> rfl
  rw [size] at valid
  intro i hi
  change i < (image layout s.pc).code.length at hi
  rw [size] at hi
  apply outside
  intro inStack
  exact entry.codeSeparate _ ⟨inStack, caller_region_contains_offset (wrapperCode s) valid i hi⟩

theorem CallerEntry.openedWrapper {layout : LinkLayout} {s : State} (entry : CallerEntry layout s) :
    (image layout s.pc).CodeLoaded (runDecoded entryCode s).mem :=
  entry.wrapperPreserved (fun _ p => entry.openedOutside p)

set_option maxRecDepth 12000 in
theorem CallerEntry.wrapperAddress {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (i : Nat) (fits : i < 188) :
    (wrapperCode s).Contains (s.pc + BitVec.ofNat 64 i) := by
  have size : (image layout s.pc).code.length = 188 := by cases layout <;> rfl
  have valid := (codeLoaded_iff.mp entry.wrapper).2.1
  rw [size] at valid
  exact caller_region_contains_offset (wrapperCode s) valid i fits

theorem CallerEntry.wrapperFetch {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (off : Nat) (fits : off + 4 ≤ 188) :
    ∀ j < 4, (callScope layout s).protected ((s.pc + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inl (entry.wrapperAddress (off + j) (by omega)))

end Discv5.IDVerify.ARM64
