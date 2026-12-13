import Proofs.Discv5IDVerifyARM64VerifySetup

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice regionSlice_inside
  regionSlice_valid readGrant_slice writeGrant_slice regionSlices_disjoint)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 12000

private theorem readTransfer {m n : Memory} {r : Region} (before : Readable m r)
    (reads : ∀ p len, m.canRead p len = true → n.canRead p len = true) : Readable n r :=
  ⟨before.valid, fun p hp => reads p 1 (before.bytes p hp)⟩

private theorem writeTransfer {m n : Memory} {r : Region} (before : Writable m r)
    (reads : ∀ p len, m.canRead p len = true → n.canRead p len = true)
    (perms : ∀ p, n.perm p = m.perm p) : Writable n r :=
  ⟨readTransfer before.toReadable reads, fun p hp => memoryCanWrite perms (before.writes p hp)⟩

theorem verifyStackWindow {initial child : State} {layout : LinkLayout}
    (regs : VerifyRegisters initial child layout) :
    Secp256k1Verify.ARM64.stack child = regionSlice (stack initial) 0 1856 := by
  unfold Secp256k1Verify.ARM64.stack stack stackRegion regionSlice
  rw [regs.sp, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem admitVerify {layout : LinkLayout} {initial after child : State}
    (entry : CallerEntry layout initial) (image : VerifyLinked layout initial)
    (h : Hashed initial after) (regs : VerifyRegisters initial child layout)
    (mem : child.mem = after.mem) :
    Verifier.Entry child ∧ Verifier.CurveConstants child := by
  have sourceEq : Secp256k1Verify.ARM64.input child = callerKey initial := by
    unfold Secp256k1Verify.ARM64.input
    rw [regs.key]
    rfl
  have digestEq : Secp256k1Verify.ARM64.hash child = digestBuffer initial := by
    unfold Secp256k1Verify.ARM64.hash
    rw [regs.digest]
    rfl
  have sigEq : Secp256k1Verify.ARM64.signature child = callerSignature initial := by
    unfold Secp256k1Verify.ARM64.signature
    rw [regs.signature]
    rfl
  have destEq : Secp256k1Verify.ARM64.output child = output initial := by
    unfold Secp256k1Verify.ARM64.output
    rw [regs.output]
    rfl
  have imageEq : Verifier.linked child = verifyImage layout initial := by
    unfold Secp256k1Verify.ARM64.linked
    rw [regs.pc]
    rfl
  have signatureInside := regionSlice_inside (callerHeader initial) 96 64 entry.headerGrant.valid
    (by change 96 + 64 ≤ 1064; decide)
  have signatureGrant : Readable initial.mem (callerSignature initial) :=
    ⟨regionSlice_valid _ 96 64 entry.headerGrant.valid (by change 96 + 64 ≤ 1064; decide),
      fun p hp => entry.headerGrant.bytes p (signatureInside p hp)⟩
  have stackGrant : Writable initial.mem (regionSlice (stack initial) 0 1856) := by
    have bound : 0 + 1856 ≤ (stack initial).bytes := by change 0 + 1856 ≤ 2144; decide
    have inside := regionSlice_inside _ 0 1856 entry.stackGrant.toReadable.valid bound
    exact ⟨⟨regionSlice_valid _ _ _ entry.stackGrant.toReadable.valid bound,
      fun p hp => entry.stackGrant.bytes p (inside p hp)⟩,
      fun p hp => entry.stackGrant.writes p (inside p hp)⟩
  have digestGrant : Readable initial.mem (digestBuffer initial) := by
    rw [digestWindow]
    have bound : 2016 + 32 ≤ (stack initial).bytes := by change 2016 + 32 ≤ 2144; decide
    have inside := regionSlice_inside _ 2016 32 entry.stackGrant.toReadable.valid bound
    exact ⟨regionSlice_valid _ _ _ entry.stackGrant.toReadable.valid bound,
      fun p hp => entry.stackGrant.bytes p (inside p hp)⟩
  have stackInside := regionSlice_inside (stack initial) 0 1856 entry.stackGrant.toReadable.valid
    (by change 0 + 1856 ≤ 2144; decide)
  have digestInside : ∀ p, (digestBuffer initial).Contains p → (stack initial).Contains p := by
    rw [digestWindow]
    exact regionSlice_inside _ _ _ entry.stackGrant.toReadable.valid (by change 2016 + 32 ≤ 2144; decide)
  have lowerStack := verifyStackWindow regs
  have preserve p (hp : (verifyImage layout initial).Contains p) : child.mem.cells p = initial.mem.cells p := by
    rw [mem]
    exact h.outside p (fun atStack => image.separate p ⟨atStack, hp⟩)
  have loaded : ∀ r, (Verifier.images child.pc r).CodeLoaded child.mem := by
    rw [regs.pc]
    intro r
    apply Discv5.Hash.ARM64.native_image_preserved (image.code r)
    intro i hi
    exact preserve _ (image.footprint r i hi)
  have table := image.table.preserve image.grant.valid (rfl : (verifyImage layout initial).bytes = _) preserve
  have reads : ∀ p len, initial.mem.canRead p len = true → child.mem.canRead p len = true := by
    rw [mem]
    exact h.readable
  have perms : ∀ p, child.mem.perm p = initial.mem.perm p := by
    rw [mem]
    exact h.permissions
  have under : 288 ≤ initial.sp.toNat := Nat.le_trans (by decide) entry.stackSize
  have size : 1856 ≤ child.sp.toNat := by
    rw [regs.sp, BitVec.toNat_sub_of_le]
    · change 1856 ≤ initial.sp.toNat - 288
      have := entry.stackSize
      omega
    · exact under
  have aligned : child.sp.toNat % 16 = 0 := by
    rw [regs.sp]
    exact stackRegion_aligned initial.sp 288 entry.alignment (by decide) under
  have returnAligned : (child.readReg64 .lr).toNat % 4 = 0 := by
    rw [regs.link]
    have a := (codeLoaded_iff.mp entry.wrapper).1
    change initial.pc.toNat % 4 = 0 at a
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, a]
    decide
  have stackSep {r : Region} (apart : (stack initial).Disjoint r) :
      (regionSlice (stack initial) 0 1856).Disjoint r :=
    fun p hit => apart p ⟨stackInside p hit.1, hit.2⟩
  have stackSig : (stack initial).Disjoint (callerSignature initial) :=
    fun p hit => entry.headerSeparate p ⟨hit.1, signatureInside p hit.2⟩
  have lowerDigest : (regionSlice (stack initial) 0 1856).Disjoint (digestBuffer initial) := by
    rw [digestWindow]
    exact regionSlices_disjoint _ 0 1856 2016 32 entry.stackGrant.toReadable.valid
      (by decide) (by change 2016 + 32 ≤ 2144; decide)
  refine ⟨{
    live := regs.live
    code := loaded
    stackSize := size
    stackAligned := aligned
    codeAlignment := regs.pc ▸ image.aligned
    stackGrant := lowerStack ▸ writeTransfer stackGrant reads perms
    inputGrant := sourceEq ▸ readTransfer entry.keyGrant reads
    hashGrant := digestEq ▸ readTransfer digestGrant reads
    signatureGrant := sigEq ▸ readTransfer signatureGrant reads
    continuationAligned := returnAligned
    continuationOutside := by rw [imageEq, regs.link]; exact image.continuationOutside
    outputGrant := destEq ▸ writeTransfer entry.outputGrant reads perms
    imageGrant := imageEq ▸ readTransfer image.grant reads
    stackInput := lowerStack ▸ sourceEq ▸ stackSep entry.keySeparate
    stackHash := lowerStack ▸ digestEq ▸ lowerDigest
    stackSignature := lowerStack ▸ sigEq ▸ stackSep stackSig
    stackOutput := lowerStack ▸ destEq ▸ stackSep entry.outputSeparate
    stackCode := lowerStack ▸ imageEq ▸ stackSep image.separate
    outputInput := destEq ▸ sourceEq ▸ image.outputKey
    outputHash := destEq ▸ digestEq ▸ (fun p hit => entry.outputSeparate p ⟨digestInside p hit.2, hit.1⟩)
    outputSignature := destEq ▸ sigEq ▸ image.outputSignature
    outputCode := destEq ▸ imageEq ▸ image.outputCode
    modulus := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.modulus
    inverse := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.inverse
    one := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.one
    r2 := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.r2
    seven := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.seven
    exponent := by simpa only [Secp256k1LiftX.ARM64.linkedRegion, BitVec.add_assoc, regs.pc] using table.exponent
    orderValue := regs.pc ▸ table.orderValue
    orderInverse := regs.pc ▸ table.orderInverse
    orderOne := regs.pc ▸ table.orderOne
    orderR2 := regs.pc ▸ table.orderR2
    inverseExponent := regs.pc ▸ table.inverseExponent
    lowS := regs.pc ▸ table.lowS
  }, ⟨regs.pc ▸ table.gx, regs.pc ▸ table.gy, regs.pc ▸ table.b3, regs.pc ▸ table.exp⟩⟩

end Discv5.IDVerify.ARM64
