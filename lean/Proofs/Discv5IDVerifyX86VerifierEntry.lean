import Proofs.Discv5IDVerifyX86VerifierLoader

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily routineOffset image_address image_fits)

open Discv5.Imported.Secp256k1Verify.X86_64 (globalField)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable)

structure VerifierPlacement (outer : BorrowScope) (authority : Authority) (base : Val)
    (layout : LinkLayout) (initial : Cpu) : Prop where
  image : VerifierImageSeparation outer base layout initial
  stack : (stackRegion (initial.regs.get .rsp - 256#64) 1808).Valid
  key : (Region.mk (initial.regs.get .rdi) 33).Valid
  digest : (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Valid
  signature : (Region.mk (initial.regs.get .rdx + 96#64) 64).Valid
  result : (Region.mk (initial.regs.get .r8) 8).Valid
  link : (hashLinkRegion initial).Valid
  room : 1808 ≤ (initial.regs.get .rsp - 256#64).toNat
  aligned : (initial.regs.get .rsp - 256#64).toNat % 16 = 8
  imageAligned : (base + BitVec.ofInt 64 (verifyOffset layout)).toNat % 8 = 0
  separate : ∀ p, (verifyBorrow base layout initial).exclusive p → ¬(verifyBorrow base layout initial).shared p
  distinctWrites : (stackRegion (initial.regs.get .rsp - 256#64) 1808).Disjoint (Region.mk (initial.regs.get .r8) 8)
  linkCanonical : canonical (base + 0x99#64) = true
  linkExternal : ¬(verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains (base + 0x99#64)
  canonicalData : ∀ p, (verifyBorrow base layout initial).protected p → canonical p = true
  reads : ∀ p, (verifyBorrow base layout initial).protected p → authority.readable p
  writes : ∀ p, (verifyBorrow base layout initial).exclusive p → authority.writable p
  code : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p → authority.executable p
  wx : ∀ p, authority.executable p → ¬authority.writable p
  rights : ScopedAuthority (verifyBorrow base layout initial) authority
  held : ∀ p, (verifyBorrow base layout initial).protected p → outer.protected p
  owned : ∀ p, (verifyBorrow base layout initial).exclusive p → outer.exclusive p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem verifier_loader_entry {outer : BorrowScope} {authority : Authority} {base : Val} {layout : LinkLayout}
    {initial child : Cpu} (args : VerifyBoundary base layout initial child)
    (placed : VerifierPlacement outer authority base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) child.mem) :
    Verify.Entry child authority ∧ ScopedAuthority (Verify.scope child) authority ∧
      Verify.CurveConstants child ∧ Verify.FieldConstants child ∧ child.rip.toNat % 8 = 0 ∧
      (∀ p, (Verify.scope child).protected p → outer.protected p) ∧
      (∀ p, (Verify.scope child).exclusive p → outer.exclusive p) := by
  let vbase := base + BitVec.ofInt 64 (verifyOffset layout)
  have stackEq : Discv5.Imported.Secp256k1Verify.X86_64.stack child =
      stackRegion (initial.regs.get .rsp - 256#64) 1808 := by unfold Discv5.Imported.Secp256k1Verify.X86_64.stack; rw [args.stackPtr]
  have imageEq : Discv5.Imported.Secp256k1Verify.X86_64.linked child = verifierRegion vbase := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.linked verifierRegion
    rw [args.ip]
  have inputEq : Discv5.Imported.Secp256k1Verify.X86_64.input child = ⟨initial.regs.get .rdi, 33⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.input
    rw [args.keyPtr]
  have hashEq : Discv5.Imported.Secp256k1Verify.X86_64.hash child = ⟨initial.regs.get .rsp - 248#64 + 160#64, 32⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.hash
    rw [args.hashPtr]
  have signatureEq : Discv5.Imported.Secp256k1Verify.X86_64.signature child = ⟨initial.regs.get .rdx + 96#64, 64⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.signature
    rw [args.signaturePtr]
  have outputEq : Discv5.Imported.Secp256k1Verify.X86_64.output child = ⟨initial.regs.get .r8, 8⟩ := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.output
    rw [args.outputPtr]
  have linkEq : Discv5.Imported.Secp256k1Verify.X86_64.link child = hashLinkRegion initial := by
    unfold Discv5.Imported.Secp256k1Verify.X86_64.link hashLinkRegion
    rw [args.stackPtr]
  have gainRead {r : Region} (valid : r.Valid)
      (restrict : ∀ p, r.Contains p → (verifyBorrow base layout initial).protected p) :
      Readable r authority := ⟨valid, fun p hit => ⟨placed.canonicalData _ (restrict p hit), placed.reads _ (restrict p hit)⟩⟩
  have gainWrite {r : Region} (valid : r.Valid)
      (restrict : ∀ p, r.Contains p → (verifyBorrow base layout initial).exclusive p) :
      Writable r authority :=
    ⟨valid, fun p hit => ⟨placed.canonicalData _ (.inr (restrict p hit)), placed.writes _ (restrict p hit)⟩⟩
  have c : Verify.CurveConstants child := by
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
  have f : Verify.FieldConstants child := by
    have h := resident.field
    constructor <;> rw [args.ip]
    exact h.modulus
    exact h.inverse
    exact h.one
    exact h.tripleB
    exact h.exponent
  refine ⟨?_, args.scope.symm ▸ placed.rights, c, f, args.ip.symm ▸ placed.imageAligned,
    args.scope.symm ▸ placed.held, args.scope.symm ▸ placed.owned⟩
  refine ⟨args.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, args.stackPtr.symm ▸ placed.room,
    args.stackPtr.symm ▸ placed.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f.exponent⟩
  · intro r
    rw [args.ip]
    exact resident.code (.basic r)
  · intro r
    rw [args.ip]
    refine ⟨?_, placed.wx⟩
    intro i hi
    change i < Crypto.Keccak256.byteLength ((fullFamily vbase).bytes (.basic r)) at hi
    have fit := image_fits vbase (.basic r)
    change canonical ((fullFamily vbase).address (.basic r) + BitVec.ofNat 64 i) = true ∧
      authority.executable ((fullFamily vbase).address (.basic r) + BitVec.ofNat 64 i)
    rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    have seen := caller_region_contains_offset _ placed.image.fit (routineOffset (.basic r) + i)
      (by change _ < 0x1998; omega)
    exact ⟨placed.canonicalData _ (.inl (.inr (.inr (.inr (.inl seen))))), placed.code _ seen⟩
  · rw [imageEq]; exact gainRead placed.image.fit (fun _ p => .inl (.inr (.inr (.inr (.inl p)))))
  · rw [inputEq]; exact gainRead placed.key (fun _ p => .inl (.inl p))
  · rw [hashEq]; exact gainRead placed.digest (fun _ p => .inl (.inr (.inl p)))
  · rw [signatureEq]; exact gainRead placed.signature (fun _ p => .inl (.inr (.inr (.inl p))))
  · rw [outputEq]; exact gainWrite placed.result (fun _ p => .inr p)
  · rw [stackEq]; exact gainRead placed.stack (fun _ p => .inr (.inl p))
  · rw [stackEq]; exact gainWrite placed.stack (fun _ p => .inl p)
  · rw [linkEq]; exact gainRead placed.link (fun _ p => .inl (.inr (.inr (.inr (.inr p)))))
  · rw [stackEq, inputEq]; exact fun p hit => placed.separate p (.inl hit.1) (.inl hit.2)
  · rw [stackEq, hashEq]; exact fun p hit => placed.separate p (.inl hit.1) (.inr (.inl hit.2))
  · rw [stackEq, signatureEq]; exact fun p hit => placed.separate p (.inl hit.1) (.inr (.inr (.inl hit.2)))
  · rw [stackEq, outputEq]; exact placed.distinctWrites
  · rw [stackEq, imageEq]; exact fun p hit => placed.separate p (.inl hit.1) (.inr (.inr (.inr (.inl hit.2))))
  · rw [outputEq, inputEq]; exact fun p hit => placed.separate p (.inr hit.1) (.inl hit.2)
  · rw [outputEq, hashEq]; exact fun p hit => placed.separate p (.inr hit.1) (.inr (.inl hit.2))
  · rw [outputEq, signatureEq]; exact fun p hit => placed.separate p (.inr hit.1) (.inr (.inr (.inl hit.2)))
  · rw [outputEq, imageEq]; exact fun p hit => placed.separate p (.inr hit.1) (.inr (.inr (.inr (.inl hit.2))))
  · rw [outputEq, linkEq]; exact fun p hit => placed.separate p (.inr hit.1) (.inr (.inr (.inr (.inr hit.2))))
  · change canonical (child.mem.readSize .q (child.regs.get .rsp)) = true
    rw [args.linkWord]; exact placed.linkCanonical
  · change ¬(Discv5.Imported.Secp256k1Verify.X86_64.linked child).Contains (child.mem.readSize .q (child.regs.get .rsp))
    rw [imageEq, args.linkWord]; exact placed.linkExternal
  · exact f.modulus
  · rw [globalField, BitVec.add_assoc, show 0x17c8#64 + 32#64 = 0x17e8#64 from rfl, f.inverse]
    rfl
  · rw [globalField, BitVec.add_assoc, args.ip]
    exact resident.montgomeryOne
  · rw [globalField, BitVec.add_assoc, args.ip]
    exact resident.montgomeryR2
  · rw [args.ip]
    exact resident.montgomerySeven
  · rw [args.ip]
    exact resident.squareExponent

end Discv5.IDVerify.X86_64
