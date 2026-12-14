import Proofs.Discv5IDVerifyX86HashInput
import Proofs.Discv5IDVerifyX86Reference

namespace Discv5.IDVerify.X86_64

open X86
open AES128GHASH.RV64 (octets)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Bucket.X86_64 (writeN_outside)
open Discv5.Imported

theorem hash_digest_octets {m : Mem} {p : Val} {digest : Vector UInt8 32}
    (bytes : memoryBytes32 (byteView m) p = digest.map UInt8.toBitVec) :
    octets (byteView m) p 32 = digest.toList := by
  apply List.ext_getElem
  · simp [octets]
  · intro i fit _
    have inside : i < 32 := by simpa using fit
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) bytes
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets]
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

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

theorem verifier_call_input (linked : LinkLayout) (base : Val) (parent : Cpu) (input : Input)
    (live : parent.ms = none)
    (key : octets (byteView parent.mem) (parent.regs.get .rbx) 33 = input.publicKey.toList)
    (digest : memoryBytes32 (byteView parent.mem) (parent.regs.get .rsp + 160#64) =
      input.digest.map UInt8.toBitVec)
    (signature : octets (byteView parent.mem) (parent.regs.get .rbp + 96#64) 64 = input.signature.data.toList)
    (apartKey : ∀ i < 33,
      ∀ j < 8, parent.regs.get .rbx + BitVec.ofNat 64 i ≠ parent.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (apartDigest : ∀ i < 32,
      ∀ j < 8, parent.regs.get .rsp + 160#64 + BitVec.ofNat 64 i ≠ parent.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (apartSignature : ∀ i < 64,
      ∀ j < 8, parent.regs.get .rbp + 96#64 + BitVec.ofNat 64 i ≠ parent.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
    let child := verifierCall linked base (execute verifySetup parent)
    Secp256k1Verify.X86_64.nativeInput child =
      Secp256k1Verify.inputOfBytes input.publicKey.toList input.digest.toList input.signature.data.toList := by
  let prepared := execute verifySetup parent
  let child := verifierCall linked base prepared
  have prep := verify_setup_effect parent live
  have stack := prep.retained .rsp (by decide) (by decide) (by decide) (by decide)
  have keyAddress : child.regs.get .rdi = parent.regs.get .rbx := prep.key
  have digestAddress : child.regs.get .rsi = parent.regs.get .rsp + 160#64 := prep.hash
  have signatureAddress : child.regs.get .rdx = parent.regs.get .rbp + 96#64 := prep.signature
  have frame (p : Val) (n : Nat)
      (apart : ∀ i < n, ∀ j < 8, p + BitVec.ofNat 64 i ≠ parent.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) :
      octets (byteView child.mem) p n = octets (byteView parent.mem) p n := by
    simp only [octets, byteView_read]
    apply List.map_congr_left
    intro i within
    have same : child.mem.read (p + BitVec.ofNat 64 i) = parent.mem.read (p + BitVec.ofNat 64 i) := by
      change (prepared.mem.writeSize .q (prepared.regs.get .rsp - 8#64) _).read _ = _
      rw [prep.memory, stack, Mem.writeSize, writeN_outside]
      exact apart i (List.mem_range.mp within)
    rw [same]
  change Secp256k1Verify.X86_64.nativeInput child = _
  rw [native_input, keyAddress, digestAddress, signatureAddress, (frame _ _ apartKey).trans key,
    (frame _ _ apartDigest).trans (hash_digest_octets digest), (frame _ _ apartSignature).trans signature]

end Discv5.IDVerify.X86_64
