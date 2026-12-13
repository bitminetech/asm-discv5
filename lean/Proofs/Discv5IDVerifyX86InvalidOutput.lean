import Proofs.Discv5IDVerifyX86ThroughVerifier

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (Environment)
open Discv5.Hash.X86_64 (writableStack digestOutput)

theorem invalid_output_from_entry {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {caller verifierAuthority : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {initial domain challenge ephemeral before hashed final : Cpu}
    {t td tc te tf verifierTick : Nat}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout caller .destination te tf ephemeral before)
    (hash : HashStage env base layout caller sha keccak shaWord keccakWord tf initial before hashed)
    (verify : VerifyStage env base layout caller verifierAuthority verifierTick initial hashed final)
    (invalid : reference (inputs initial) = .invalidKey)
    (outputFit : (output initial).Valid)
    (held : ∀ p, (output initial).Contains p → outer.protected p)
    (offSaved : ∀ p, (output initial).Contains p → 48 ≤ (p - savedBase initial).toNat)
    (offPayload : ∀ p, (output initial).Contains p →
      ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ p, (output initial).Contains p →
      ∀ i < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 i)
    (offHash : ∀ p, (output initial).Contains p →
      let child := Edge.digest.enter layout base (execute digestSetup before)
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p) :
    final.mem.readSize .q (initial.regs.get .r8) = initial.mem.readSize .q (initial.regs.get .r8) := by
  let hashChild := Edge.digest.enter layout base (execute digestSetup before)
  let verifyChild := verifierCall layout base (execute verifySetup hashed)
  have copies : CopySequence base initial domain challenge ephemeral before :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, stack, _, _, resultPtr⟩ := copies.arguments live
  obtain ⟨hashSP, _, _, hashOutput⟩ := hash_return_registers fourth.result.live hash.abi
  have digestSetupEffect := digest_setup_effect before fourth.result.live
  have hashReadySP := (digestSetupEffect.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  have verifySetupEffect := verify_setup_effect hashed hash.live
  have verifyReadySP := (verifySetupEffect.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans (hashSP.trans stack)
  have resultAddress : Discv5.Imported.Secp256k1Verify.X86_64.output verifyChild = output initial := by
    have pointer : verifyChild.regs.get .rcx = initial.regs.get .r8 :=
      verifySetupEffect.output.trans (hashOutput.trans resultPtr)
    exact congrArg (fun address => (⟨address, 8⟩ : Region)) pointer
  have retained := verify.answer
  rw [invalid] at retained
  have frames := copy_window_frames live first second third fourth
  apply Mem.readN_congr
  intro i width
  change i < 8 at width
  let p := initial.regs.get .r8 + BitVec.ofNat 64 i
  have inside : (output initial).Contains p :=
    Crypto.ARM64.Imported.caller_region_contains_offset (output initial) outputFit i width
  have acrossCopy := (frames.original live p (held p inside) (offSaved p inside)
    (offPayload p inside) (offLink p inside)).2.2.2.2
  have acrossDigestCall : hashChild.mem.read p = before.mem.read p := by
    change ((execute digestSetup before).mem.writeSize .q _ _).read p = _
    rw [digestSetupEffect.memory, hashReadySP, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    exact offLink p inside
  obtain ⟨offStack, offDigest⟩ := offHash p inside
  have acrossHash := hash.frame p (held p inside) offStack offDigest
  have acrossVerifyCall : verifyChild.mem.read p = hashed.mem.read p := by
    change ((execute verifySetup hashed).mem.writeSize .q _ _).read p = _
    rw [verifySetupEffect.memory, verifyReadySP, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    exact offLink p inside
  exact (retained p (by rw [resultAddress]; exact inside)).trans
    (acrossVerifyCall.trans (acrossHash.trans (acrossDigestCall.trans acrossCopy)))

end Discv5.IDVerify.X86_64
