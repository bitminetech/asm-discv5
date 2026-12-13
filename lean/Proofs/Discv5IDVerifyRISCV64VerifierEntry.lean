import Proofs.Discv5IDVerifyRISCV64VerifierLoader

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager)
open Discv5.Imported.Secp256k1Verify.RISCV64
  (CallableEntry CurveConstants LiftTable fetchRegion images)

structure VerifierPlacement (linked : LinkLayout) (initial : CPU) : Prop where
  room : 1936 ≤ (frameSP initial).toNat
  stackAligned : (frameSP initial).toNat % 16 = 0
  stackRead : Readable initial.mem (stackRegion (frameSP initial) 1936)
  stackWrite : Writable initial.mem (stackRegion (frameSP initial) 1936)
  key : (Region.mk (initial.reg 10) 33).Valid
  keyRead : ∀ p, (Region.mk (initial.reg 10) 33).Contains p → initial.mem.canRead p 1 = true
  digest : (Region.mk (frameSP initial + 272#64) 32).Valid
  digestRead : ∀ p, (Region.mk (frameSP initial + 272#64) 32).Contains p → initial.mem.canRead p 1 = true
  signature : (Region.mk (initial.reg 12 + 96#64) 64).Valid
  signatureRead : ∀ p, (Region.mk (initial.reg 12 + 96#64) 64).Contains p → initial.mem.canRead p 1 = true
  output : Writable initial.mem (Region.mk (initial.reg 14) 8)
  image : Readable initial.mem (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked))
  fetch : ∀ r,
    let base := linkedAddress linked + Edge.verify.targetOffset linked
    initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true
  fetchAligned : ∀ r, ((images (linkedAddress linked + Edge.verify.targetOffset linked)).address r).toNat % 2 = 0
  separate : ∀ p, (verifierBorrow linked initial).exclusive p → ¬(verifierBorrow linked initial).shared p
  distinctWrites : (stackRegion (frameSP initial) 1936).Disjoint (Region.mk (initial.reg 14) 8)
  returnExternal : ¬(verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains
    (linkedAddress linked + 0x74#64)
  returnEven : (linkedAddress linked + 0x74#64).toNat % 2 = 0

private theorem canRead_retained {initial child : CPU} (permissions : SamePermission initial child)
    (eager : KeepsEager initial.mem child.mem) (p : Addr) (read : initial.mem.canRead p 1 = true) :
    child.mem.canRead p 1 = true := by
  have readData : ((initial.mem.perm p).r = true) ∧ initial.mem.isLazyFree p = false := by
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree] using read
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, ← permissions p,
    readData.1, eager p readData.2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 7000000 in
theorem verifier_loader_entry {linked : LinkLayout} {initial hashed child : CPU}
    (args : VerifierArguments linked initial hashed child) (placed : VerifierPlacement linked initial)
    (resident : VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked) child.mem)
    (permissions : SamePermission initial child) (eager : KeepsEager initial.mem child.mem) :
    CallableEntry child ∧ CurveConstants child ∧
      (∀ r, initial.mem.canExec (fetchRegion child.pc r).base (fetchRegion child.pc r).bytes = true) := by
  let base := linkedAddress linked + Edge.verify.targetOffset linked
  have stackEq : Discv5.Imported.Secp256k1Verify.RISCV64.stack child =
      stackRegion (frameSP initial) 1936 := by unfold Discv5.Imported.Secp256k1Verify.RISCV64.stack; rw [args.stackPtr]
  have imageEq : Discv5.Imported.Secp256k1Verify.RISCV64.linked child = verifierRegion base := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.linked verifierRegion
    rw [args.ip]
  have keyEq : Discv5.Imported.Secp256k1Verify.RISCV64.source child = ⟨initial.reg 10, 33⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.source
    rw [args.keyPtr]
  have hashEq : Discv5.Imported.Secp256k1Verify.RISCV64.hash child = ⟨frameSP initial + 272#64, 32⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.hash
    rw [args.digestPtr]
  have signatureEq : Discv5.Imported.Secp256k1Verify.RISCV64.signature child = ⟨initial.reg 12 + 96#64, 64⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.signature
    rw [args.signaturePtr]
  have outputEq : Discv5.Imported.Secp256k1Verify.RISCV64.destination child = ⟨initial.reg 14, 8⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.destination
    rw [args.outputPtr]
  have takeRead {r : Region} (region : Readable initial.mem r) : Readable child.mem r :=
    ⟨region.extent, region.aligned, fun p hit => canRead_retained permissions eager p (region.bytes p hit)⟩
  have takeWrite {r : Region} (region : Writable initial.mem r) : Writable child.mem r := by
    refine ⟨region.extent, region.aligned, ?_⟩
    intro p hit
    have access := region.bytes p hit
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, ← permissions p] using access
  have original r : initial.mem.canExec (fetchRegion child.pc r).base (fetchRegion child.pc r).bytes = true := by
    rw [args.ip]
    exact placed.fetch r
  have canExec r : child.mem.canExec (fetchRegion child.pc r).base (fetchRegion child.pc r).bytes = true := by
    apply (allPerm_true_iff child.mem (·.x) _ _).mpr
    intro i hi
    rw [← permissions]
    exact (allPerm_true_iff initial.mem (·.x) _ _).mp (original r) i hi
  have lift : LiftTable child := by
    have h := resident.lift
    constructor <;> rw [args.ip]
    exact h.modulus
    exact h.inverse
    exact h.r2
    exact h.seven
    exact h.one
    exact h.exponent
  have curve : CurveConstants child := by
    have h := resident.curve
    constructor <;> rw [args.ip]
    exact h.orderValue
    exact h.orderInverse
    exact h.orderOne
    exact h.orderR2
    exact h.orderExponent
    exact h.halfOrderValue
    exact h.gx
    exact h.gy
    exact h.fieldOne
    exact h.b3
    exact h.affineExponent
    exact h.fieldModulus
    exact h.fieldInverse
    exact h.fieldRadixSquare
  refine ⟨⟨?_, canExec, lift⟩, curve, original⟩
  refine ⟨args.ip.symm ▸ resident.code, ?_, args.stackPtr.symm ▸ placed.room, args.stackPtr.symm ▸ placed.stackAligned,
    ?_, ?_, keyEq.symm ▸ placed.key, ?_, hashEq.symm ▸ placed.digest, ?_, signatureEq.symm ▸ placed.signature,
    ?_, ?_, ?_, ?_, ?_, args.returnPC.symm ▸ placed.returnEven, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_⟩
    · rw [args.ip]; exact placed.fetchAligned r
    · apply (allPerm_true_iff child.mem (·.x) _ _).mpr
      intro i hi
      exact (allPerm_true_iff child.mem (·.x) _ _).mp (canExec r) i (by change i < byteLength ((images child.pc).bytes r) + 2; omega)
  · rw [stackEq]; exact takeRead placed.stackRead
  · rw [stackEq]; exact takeWrite placed.stackWrite
  · intro p hit
    exact canRead_retained permissions eager p (placed.keyRead p (keyEq ▸ hit))
  · intro p hit
    exact canRead_retained permissions eager p (placed.digestRead p (hashEq ▸ hit))
  · intro p hit
    exact canRead_retained permissions eager p (placed.signatureRead p (signatureEq ▸ hit))
  · rw [imageEq]; exact takeRead placed.image
  · rw [stackEq, imageEq]; exact fun p h => placed.separate p (.inl h.1) (.inl h.2)
  · rw [outputEq, imageEq]; exact fun p h => placed.separate p (.inr h.1) (.inl h.2)
  · rw [imageEq, args.returnPC]; exact placed.returnExternal
  · rw [outputEq]; exact takeWrite placed.output
  · rw [stackEq, keyEq]; exact fun p h => placed.separate p (.inl h.1) (.inr (.inl h.2))
  · rw [stackEq, hashEq]; exact fun p h => placed.separate p (.inl h.1) (.inr (.inr (.inl h.2)))
  · rw [stackEq, signatureEq]; exact fun p h => placed.separate p (.inl h.1) (.inr (.inr (.inr h.2)))
  · rw [stackEq, outputEq]; exact placed.distinctWrites
  · rw [outputEq, keyEq]; exact fun p h => placed.separate p (.inr h.1) (.inr (.inl h.2))
  · rw [outputEq, hashEq]; exact fun p h => placed.separate p (.inr h.1) (.inr (.inr (.inl h.2)))
  · rw [outputEq, signatureEq]; exact fun p h => placed.separate p (.inr h.1) (.inr (.inr (.inr h.2)))

end Discv5.IDVerify.RISCV64
