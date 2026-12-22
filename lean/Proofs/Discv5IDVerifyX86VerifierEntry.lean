import Proofs.Discv5IDVerifyX86VerifierLoader

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Discv5.IDVerify.Supplier.X86_64 (Access linked input link stack signature output scope)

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
  keyAligned : (initial.regs.get .rdi).toNat % 8 = 0
  resultAligned : (initial.regs.get .r8).toNat % 8 = 0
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

set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

theorem verifier_loader_entry {outer : BorrowScope} {authority : Authority} {base : Val} {layout : LinkLayout}
    {initial child : Cpu} (args : VerifyBoundary base layout initial child)
    (placed : VerifierPlacement outer authority base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial authority child.mem) :
    Verify.Entry child authority ∧ ScopedAuthority (Verify.scope child) authority ∧
      (∀ p, (Verify.scope child).protected p → outer.protected p) ∧
      (∀ p, (Verify.scope child).exclusive p → outer.exclusive p) := by
  have mounted : Supplier.X86_64.Mounted child.rip
      (Crypto.Secp256k1.Verify.X86_64.localSP child) authority child.mem := by
    rw [args.ip,Crypto.Secp256k1.Verify.X86_64.localSP,args.stackPtr]
    exact resident
  have text : linked child = verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout)) := by
    rw [linked,args.ip]
  have gainRead {r : Region} (valid : r.Valid)
      (restrict : ∀ p, r.Contains p → (scope child).protected p) : Readable authority r := by
    rw [args.scope] at restrict
    exact ⟨valid,fun p hit => ⟨placed.canonicalData _ (restrict p hit),placed.reads _ (restrict p hit)⟩⟩
  have gainWrite {r : Region} (valid : r.Valid)
      (restrict : ∀ p, r.Contains p → (scope child).exclusive p) : Writable authority r := by
    rw [args.scope] at restrict
    exact ⟨valid,fun p hit => ⟨placed.canonicalData _ (.inr (restrict p hit)),placed.writes _ (restrict p hit)⟩⟩
  have sep : ∀ p, (scope child).exclusive p → ¬(scope child).shared p := args.scope.symm ▸ placed.separate
  have stackValid : (Supplier.X86_64.stack child).Valid := by
    unfold Supplier.X86_64.stack Crypto.Secp256k1.Verify.X86_64.privateStack
    rw [args.stackPtr]; exact placed.stack
  have access : Access child authority := by
    refine ⟨args.live,fun r => mounted.code r,text.symm ▸ placed.code,placed.wx,
      gainRead (text.symm ▸ placed.image.fit) (fun _ hit => .inl (.inr (.inr (.inr (.inl hit))))),
      gainRead ?_ (fun _ hit => .inl (.inl hit)),gainRead ?_ (fun _ hit => .inl (.inr (.inl hit))),
      gainRead ?_ (fun _ hit => .inl (.inr (.inr (.inl hit)))),gainWrite ?_ (fun _ hit => .inr hit),
      gainRead stackValid (fun _ hit => .inr (.inl hit)),gainWrite stackValid (fun _ hit => .inl hit),
      gainRead ?_ (fun _ hit => .inl (.inr (.inr (.inr (.inr hit))))),
      args.stackPtr.symm ▸ placed.room,args.stackPtr.symm ▸ placed.aligned,
      args.keyPtr.symm ▸ placed.keyAligned,args.outputPtr.symm ▸ placed.resultAligned,
      fun p hit => sep p (.inl hit.1) (.inl hit.2),
      fun p hit => sep p (.inl hit.1) (.inr (.inl hit.2)),
      fun p hit => sep p (.inl hit.1) (.inr (.inr (.inl hit.2))),?_,
      fun p hit => sep p (.inl hit.1) (.inr (.inr (.inr (.inl hit.2)))),
      fun p hit => sep p (.inr hit.1) (.inl hit.2),
      fun p hit => sep p (.inr hit.1) (.inr (.inl hit.2)),
      fun p hit => sep p (.inr hit.1) (.inr (.inr (.inl hit.2))),
      fun p hit => sep p (.inr hit.1) (.inr (.inr (.inr (.inl hit.2)))),
      fun p hit => sep p (.inr hit.1) (.inr (.inr (.inr (.inr hit.2)))),?_,?_⟩
    · unfold input Crypto.Secp256k1.Verify.X86_64.keyBuffer
      rw [args.keyPtr]; exact placed.key
    · unfold Supplier.X86_64.hash Crypto.Secp256k1.Verify.X86_64.messageBuffer
      rw [args.hashPtr]; exact placed.digest
    · unfold signature Crypto.Secp256k1.Verify.X86_64.signatureBuffer
      rw [args.signaturePtr]; exact placed.signature
    · unfold Supplier.X86_64.output Crypto.Secp256k1.Verify.X86_64.resultBuffer
      rw [args.outputPtr]; exact placed.result
    · unfold link Crypto.Secp256k1.Verify.X86_64.returnSlot
      rw [args.stackPtr]; exact placed.link
    · unfold Supplier.X86_64.stack Crypto.Secp256k1.Verify.X86_64.privateStack Supplier.X86_64.output Crypto.Secp256k1.Verify.X86_64.resultBuffer
      rw [args.stackPtr,args.outputPtr]; exact placed.distinctWrites
    · rw [CallerABI.returnPC,args.linkWord]; exact placed.linkCanonical
    · rw [text,CallerABI.returnPC,args.linkWord]; exact placed.linkExternal
  refine ⟨access.enter mounted,?_,?_,?_⟩
  · rw [args.scope]; exact placed.rights
  · rw [args.scope]; exact placed.held
  · rw [args.scope]; exact placed.owned

end Discv5.IDVerify.X86_64
