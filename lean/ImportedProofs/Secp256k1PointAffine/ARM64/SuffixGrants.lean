import ImportedProofs.Secp256k1PointAffine.ARM64.SuffixValue

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.P256.ModMul.ARM64 (Operands inverse)
open Crypto.P256.ModPow.ARM64 (assigned_reads assigned_writes)

structure ProductAccess (s : Arm64.State) : Prop where
  read : ∀ slot : CoordinateSlot, ReadBlock s.mem (slot.address s)
  outputX : WriteBlock s.mem (CoordinateSlot.outputX.address s)
  outputY : WriteBlock s.mem (CoordinateSlot.outputY.address s)
  modulus : CoordinateSlot.modulus.value s = prime
  inverseWord : (readLimbs s.mem (CoordinateSlot.modulusInverse.address s)).low = 0xd838091dd2253531
  inverseReduced : CoordinateSlot.inverse.value s < prime
  oneReduced : CoordinateSlot.one.value s < prime

attribute [local irreducible] ProductSite.result

theorem ProductAccess.operands {s : Arm64.State} (h : ProductAccess s) (site : ProductSite) :
    Operands (site.callee s) := by
  have args := site.inputs s
  have left := h.read site.leftSlot
  have right := h.read site.rightSlot
  have out : WriteBlock s.mem (site.destinationSlot.address s) := by
    cases site <;> first | exact h.outputX | exact h.outputY
  have red : (site.rightSlot.value s) < prime := by
    cases site <;> first | exact h.inverseReduced | exact h.oneReduced
  constructor
  · rw [args.memory, args.left, site.argument_slots]
    exact left
  · rw [args.memory, args.right, site.argument_slots]
    exact right
  · rw [args.memory, args.modulus]
    exact h.read .modulus
  · rw [args.memory, args.modulus]
    exact (h.read .modulusInverse).first
  · unfold inverse
    rw [args.memory, args.modulus]
    change _root_.Crypto.P256.ModMul.Modulus (CoordinateSlot.modulus.value s)
      (readLimbs s.mem (CoordinateSlot.modulusInverse.address s)).low.toNat
    rw [h.modulus, h.inverseWord]
    exact record_inverse
  · rw [args.memory, args.destination, site.argument_slots]
    exact out
  · rw [args.memory, args.right, args.modulus, site.argument_slots]
    change site.rightSlot.value s < CoordinateSlot.modulus.value s
    rwa [h.modulus]

theorem ProductAccess.advance {s : Arm64.State} (h : ProductAccess s) (geom : OutputGeometry s)
    (site : ProductSite) : ProductAccess (site.result s) := by
  have supplied := h.operands site
  obtain ⟨words, wrote, _⟩ := site.memory_effect s supplied
  rw [site.argument_slots] at wrote
  constructor
  · intro slot
    rw [site.result_layout, wrote]
    exact assigned_reads _ _ _ _ (h.read slot)
  · rw [site.result_layout, wrote]
    exact assigned_writes _ _ _ _ h.outputX
  · rw [site.result_layout, wrote]
    exact assigned_writes _ _ _ _ h.outputY
  · rw [geom.kept site supplied .modulus (by cases site <;> decide)]
    exact h.modulus
  · rw [site.slot_words_kept s supplied .modulusInverse (geom.valid _) (geom.valid _)
      (geom.distinct site .modulusInverse (by cases site <;> decide))]
    exact h.inverseWord
  · rw [geom.kept site supplied .inverse (by cases site <;> decide)]
    exact h.inverseReduced
  · rw [geom.kept site supplied .one (by cases site <;> decide)]
    exact h.oneReduced

private theorem ProductAccess.suffixGrants_of_return {s : Arm64.State} (h : ProductAccess s) (geom : OutputGeometry s)
    (live : (runDecoded exit (exitEntry s)).status = .Running) : SuffixGrants s := by
  have stage1 : ProductAccess (xDecodeEntry s) := h.advance geom .xProduct
  have geom1 : OutputGeometry (xDecodeEntry s) := geom.advance .xProduct
  have stage2 : ProductAccess (yProductEntry s) := stage1.advance geom1 .xDecode
  have geom2 : OutputGeometry (yProductEntry s) := geom1.advance .xDecode
  have stage3 : ProductAccess (yDecodeEntry s) := stage2.advance geom2 .yProduct
  exact ⟨h.operands .xProduct, stage1.operands .xDecode, stage2.operands .yProduct,
    stage3.operands .yDecode, live⟩

theorem ExitGrants.advance {s : Arm64.State} (h : ExitGrants s)
    (site : ProductSite) (access : Operands (site.callee s)) :
    ExitGrants (site.result s) := by
  have sp := site.stack s
  obtain ⟨words, wrote, _⟩ := site.memory_effect s access
  constructor
  · rw [sp]
    exact h.aligned
  · intro i
    rw [sp, wrote]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (h.readable i)

private theorem ProductSite.live (site : ProductSite) {s : Arm64.State}
    (h : Operands (site.callee s)) (running : s.status = .Running) :
    (site.result s).status = .Running := by
  obtain ⟨_, _, _, _, status⟩ := Crypto.P256.ModMul.ARM64.serial_effect _ h
  have before : (site.callee s).status = .Running := (site.prepare_effect s).status.trans running
  have agrees : (site.result s).status = (site.callee s).status := by
    unfold ProductSite.result
    exact status
  exact agrees.trans before

theorem ProductAccess.suffixExitGrants {s : Arm64.State} (h : ProductAccess s) (geom : OutputGeometry s)
    (entry : ExitGrants s) : ExitGrants (exitEntry s) := by
  have a1 : ProductAccess (xDecodeEntry s) := h.advance geom .xProduct
  have g1 : OutputGeometry (xDecodeEntry s) := geom.advance .xProduct
  have a2 : ProductAccess (yProductEntry s) := a1.advance g1 .xDecode
  have g2 : OutputGeometry (yProductEntry s) := g1.advance .xDecode
  have a3 : ProductAccess (yDecodeEntry s) := a2.advance g2 .yProduct
  have e1 : ExitGrants (xDecodeEntry s) := entry.advance .xProduct (h.operands .xProduct)
  have e2 : ExitGrants (yProductEntry s) := e1.advance .xDecode (a1.operands .xDecode)
  have e3 : ExitGrants (yDecodeEntry s) := e2.advance .yProduct (a2.operands .yProduct)
  exact e3.advance .yDecode (a3.operands .yDecode)

theorem ProductAccess.suffixGrants {s : Arm64.State} (h : ProductAccess s) (geom : OutputGeometry s)
    (entry : ExitGrants s) (running : s.status = .Running) : SuffixGrants s := by
  have a1 : ProductAccess (xDecodeEntry s) := h.advance geom .xProduct
  have g1 : OutputGeometry (xDecodeEntry s) := geom.advance .xProduct
  have a2 : ProductAccess (yProductEntry s) := a1.advance g1 .xDecode
  have g2 : OutputGeometry (yProductEntry s) := g1.advance .xDecode
  have a3 : ProductAccess (yDecodeEntry s) := a2.advance g2 .yProduct
  have r1 : (xDecodeEntry s).status = .Running := ProductSite.xProduct.live (h.operands .xProduct) running
  have r2 : (yProductEntry s).status = .Running := ProductSite.xDecode.live (a1.operands .xDecode) r1
  have r3 : (yDecodeEntry s).status = .Running := ProductSite.yProduct.live (a2.operands .yProduct) r2
  have r4 : (exitEntry s).status = .Running := ProductSite.yDecode.live (a3.operands .yDecode) r3
  have exitReady : ExitGrants (exitEntry s) := h.suffixExitGrants geom entry
  have closed : Exited (exitEntry s) (runDecoded exit (exitEntry s)) := exit_effect _ exitReady
  have returned : (runDecoded exit (exitEntry s)).status = .Running := closed.status.trans r4
  exact h.suffixGrants_of_return geom returned

end Discv5.Imported.Secp256k1PointAffine.ARM64
