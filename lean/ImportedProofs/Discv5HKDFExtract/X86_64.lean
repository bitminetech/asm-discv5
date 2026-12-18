import ImportedProofs.Discv5HKDFExtract.Contract
import Proofs.HKDFSHA256.X86ExtractEqual

namespace Discv5.Imported.HKDFExtract.X86_64

open Crypto.Baseline
open Crypto.Reference (hmacScratchRequired)
open Crypto.HKDFSHA256.X86_64
open Crypto.ARM64.Imported (memoryBytes32)

abbrev native := extractSpecification

def post {base : BitVec 64} (c : ExtractInvocation base) (out : X86.Cpu) : Prop :=
  Output c.salt c.ikm c.capacity (out.regs.get .rax)
    (memoryBytes32 (Crypto.X86_64.byteView out.mem) (c.state.regs.get .rcx))

def specification : Crypto.HMACSHA256.BorrowedNative := withOutput native post

theorem equal : Stateless.Equal specification.requirements :=
  withOutput_equal native post Crypto.HKDFSHA256.X86_64.hkdf_extract.equal
    (fun c _ result => output_from_native c.salt c.ikm c.capacity _ _ (result.1.status) (result.1.mac))

/-- The boundary at the Extract call in `discv5_derive_keys`. The PRK pointer
targets the payload at offset 24 of the caller's descriptor. -/
structure DeriveKeysEntry {base : BitVec 64} (c : ExtractInvocation base)
    (frame : BitVec 64) (challenge sharedPoint : ByteArray) : Prop where
  challengeLength : challenge.size = 63
  sharedPointLength : sharedPoint.size = 33
  salt : c.salt = challengeList challenge
  ikm : c.ikm = sharedPointList sharedPoint
  saltExtent : c.saltExtent = 88
  ikmExtent : c.ikmExtent = 64
  scratchExtent : c.capacity = 136
  stackBase : frame = c.state.regs.get .rsp + 8#64
  saltAddress : c.state.regs.get .rdi = frame + 64#64
  ikmAddress : c.state.regs.get .rsi = frame
  scratchAddress : c.state.regs.get .rdx = frame + 152#64
  prkAddress : c.state.regs.get .rcx = frame + 312#64

theorem derive_keys_extract {base frame : BitVec 64} {c : ExtractInvocation base}
    {challenge sharedPoint : ByteArray} (entry : DeriveKeysEntry c frame challenge sharedPoint)
    (env : specification.Environment c) :
    ∃ (out : X86.Cpu) (events : List specification.Event),
      specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧
      specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess c.scope a) ∧
      out.regs.get .rax = 0#64 ∧
      packedOutput (memoryBytes32 (Crypto.X86_64.byteView out.mem) (frame + 312#64)) =
        EthLib.Cryptography.Hash.Hkdf.extract challenge sharedPoint := by
  obtain ⟨out, events, ran, budget, result, accesses⟩ := equal.referenceAndSafety c env
  have room : hmacScratchRequired c.ikm ≤ c.capacity := by
    rw [entry.ikm, entry.scratchExtent]
    exact derive_keys_scratch_room sharedPoint entry.sharedPointLength
  have derived := result.2.success room
  simp only [entry.salt, entry.ikm, entry.prkAddress, challengeList, sharedPointList] at derived
  exact ⟨out, events, ran, budget, result, accesses, derived⟩

end Discv5.Imported.HKDFExtract.X86_64
