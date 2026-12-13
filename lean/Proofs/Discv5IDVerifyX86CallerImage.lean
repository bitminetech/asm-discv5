import Proofs.Discv5IDVerifyX86Compose
import Proofs.Discv5IDVerifyX86HashFrame
import Proofs.Discv5IDVerifyX86VerifyRun

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64.FieldReplay (loaded)
open Discv5.Hash.X86_64 (writableStack digestOutput)


private theorem loaded_of_same_bytes {layout : LinkLayout} {base : Val} {s out : Cpu}
    (image : loaded (chunks layout) base s)
    (same : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      out.mem.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i)) :
    loaded (chunks layout) base out := by
  intro i within
  change UInt8.ofBitVec (out.mem.read (base + BitVec.ofNat 64 i)) = _
  rw [same i within]
  exact image i within

theorem CopyFrames.wrapper_image {outer : BorrowScope} {base : Val} {layout : LinkLayout}
    {initial domain challenge ephemeral destination : Cpu}
    (copies : CopyFrames outer.protected initial domain challenge ephemeral destination)
    (live : initial.ms = none) (image : loaded (chunks layout) base initial)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (saveApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      48 ≤ (base + BitVec.ofNat 64 i - savedBase initial).toNat)
    (payloadApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout), ∀ j < 155,
      base + BitVec.ofNat 64 i ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 j)
    (linkApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout), ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j) :
    loaded (chunks layout) base destination :=
  loaded_of_same_bytes image fun i h =>
    (copies.original live _ (held i h) (saveApart i h) (payloadApart i h) (linkApart i h)).2.2.2.2

theorem wrapper_image_after_hash {outer : BorrowScope} {base : Val} {layout : LinkLayout} {s out : Cpu}
    (live : s.ms = none) (image : loaded (chunks layout) base s)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (apart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let p := base + BitVec.ofNat 64 i
      let child := Edge.digest.enter layout base (execute digestSetup s)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p ∧
        ∀ j < 8, p ≠ (execute digestSetup s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (frame : ∀ p, outer.protected p →
      let child := Edge.digest.enter layout base (execute digestSetup s)
      ¬(writableStack child).Contains p → ¬(digestOutput child).Contains p →
        out.mem.read p = child.mem.read p) :
    loaded (chunks layout) base out := by
  apply loaded_of_same_bytes image
  intro i within
  obtain ⟨offStack, offDigest, offLink⟩ := apart i within
  refine (frame _ (held i within) offStack offDigest).trans ?_
  change ((execute digestSetup s).mem.writeSize .q _ _).read _ = _
  rw [(digest_setup_effect s live).memory, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact offLink

theorem wrapper_image_after_verifier {outer : BorrowScope} {base : Val} {layout : LinkLayout} {s out : Cpu}
    (image : loaded (chunks layout) base s)
    (held : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (apart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
      let p := base + BitVec.ofNat 64 i
      let child := verifierCall layout base (execute verifySetup s)
      ¬(Discv5.Imported.Secp256k1Verify.X86_64.stack child).Contains p ∧ ¬(Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p ∧
        ∀ j < 8, p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (frame : ∀ p, outer.protected p →
      let child := verifierCall layout base (execute verifySetup s)
      ¬(Discv5.Imported.Secp256k1Verify.X86_64.stack child).Contains p → ¬(Discv5.Imported.Secp256k1Verify.X86_64.output child).Contains p →
      (∀ j < 8, p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) → out.mem.read p = s.mem.read p) :
    loaded (chunks layout) base out := by
  apply loaded_of_same_bytes image
  intro i within
  obtain ⟨offStack, offOutput, offLink⟩ := apart i within
  exact frame _ (held i within) offStack offOutput offLink

end Discv5.IDVerify.X86_64
