import ImportedProofs.Secp256k1Sign.HashLoaderX86_64
import ImportedProofs.Secp256k1Sign.KeepX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (Environment byteView)
open Discv5.Hash.X86_64 (writableStack digestOutput)
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect read8_to_octets)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem hash_return_registers {linked : LinkLayout} {base : Val} {before out : Cpu}
    (live : before.ms = none)
    (abi : Discv5.Hash.X86_64.modeledABI (Edge.digest.enter linked base (execute digestSetup before)) out) :
    out.regs.get .rsp = before.regs.get .rsp ∧ out.regs.get .rbx = before.regs.get .rbx ∧
      out.regs.get .rbp = before.regs.get .rbp ∧ out.regs.get .r15 = before.regs.get .r15 := by
  have prep := digest_setup_effect before live
  have stack := prep.retained .rsp (by decide) (by decide) (by decide) (by decide)
  have callee := abi.2.2.1
  refine ⟨?_, (callee ⟨0, by decide⟩).trans (prep.retained .rbx (by decide) (by decide) (by decide) (by decide)),
    (callee ⟨1, by decide⟩).trans (prep.retained .rbp (by decide) (by decide) (by decide) (by decide)),
    (callee ⟨5, by decide⟩).trans (prep.retained .r15 (by decide) (by decide) (by decide) (by decide))⟩
  rw [abi.2.1]
  change (execute digestSetup before).regs.get .rsp - 8#64 + 8#64 = _
  exact (BitVec.sub_add_cancel _ _).trans stack

variable {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {authority : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat}
    {initial domain challenge ephemeral before out : Cpu}

/-- Keep the private key through all four copies, the CALL return slot and
    SHA-256. The other two signing arguments come from the hash ABI. -/
theorem HashStage.prepared
    (ran : HashStage env base layout authority sha keccak shaWord keccakWord tick initial before out)
    (copies : CopySequence base initial domain challenge ephemeral before)
    (frames : CopyFrames outer.protected initial domain challenge ephemeral before)
    (live : initial.ms = none)
    (key : ∀ i < 32, let p := initial.regs.get .rdi + BitVec.ofNat 64 i
      let child := Edge.digest.enter layout base (execute digestSetup before)
      outer.protected p ∧ 48 ≤ (p - savedBase initial).toNat ∧
      (∀ j < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 j) ∧
      (∀ j < 8, p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j) ∧
      ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p) :
    AtSigner (byteView out.mem) (out.regs.get .rbx) (out.regs.get .rsp + 160#64) (inputs initial) ∧
      out.regs.get .rsp = initial.regs.get .rsp - 248#64 ∧
      out.regs.get .rbx = initial.regs.get .rdi ∧ out.regs.get .r15 = initial.regs.get .r8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, stack, keyPtr, resultPtr⟩ := copies.arguments live
  obtain ⟨hashSP, hashKey, _, hashOutput⟩ := hash_return_registers copies.destinationResult.live ran.abi
  have kept := hashKey.trans keyPtr
  have prep := digest_setup_effect before copies.destinationResult.live
  have readySP := (prep.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  refine ⟨⟨?_, ?_⟩, hashSP.trans stack, kept, hashOutput.trans resultPtr⟩
  · rw [kept, caller_key_bytes]
    apply read8_to_octets
    intro i hi
    obtain ⟨held, saved, payload, link, offStack, offDigest⟩ := key i hi
    have old := frames.original live _ held saved payload link
    refine (ran.frame _ held offStack offDigest).trans (Eq.trans ?_ old.2.2.2.2)
    change ((execute digestSetup before).mem.writeSize .q _ _).read _ = _
    rw [prep.memory, readySP, Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    exact link
  · have digest := ran.digest
    have ptr : (Edge.digest.enter layout base (execute digestSetup before)).regs.get .rdx =
        out.regs.get .rsp + 160#64 := by
      rw [hashSP]
      exact prep.destination
    rw [ptr] at digest
    rw [linked_digest]
    exact digest_octets digest

end Discv5.IDSign.X86_64
