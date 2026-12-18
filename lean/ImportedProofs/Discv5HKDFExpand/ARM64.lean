import ImportedProofs.Discv5HKDFExpand.Contract
import Proofs.HKDFSHA256.ARM64ExpandEqual

namespace Discv5.Imported.HKDFExpand.ARM64

open Crypto.Baseline Crypto.HMACSHA256 Crypto.HKDFSHA256.ARM64

abbrev native := expandSpecification

def post {base : BitVec 64} (c : ExpandInvocation base) (out : Arm64.State) : Prop :=
  result (out.mem) c.buffers c.prk c.info c.length (out.readReg64 .x0)

def specification : BorrowedNative := withOutput native post

theorem equal : Stateless.Equal specification.requirements :=
  withOutput_equal native post Crypto.HKDFSHA256.ARM64.hkdf_expand.equal
    (fun c _ result => result_from_native _ c.buffers c.prk c.info c.length _ (result.status) (result.success))

def frame {base : BitVec 64} (c : ExpandInvocation base) : BitVec 64 :=
  c.state.sp

theorem derive_keys_expand {base : BitVec 64} {c : ExpandInvocation base}
    {key initiator recipient : ByteArray}
    (entry : Entry (frame c) c.buffers c.prk c.info c.length key initiator recipient)
    (env : specification.Environment c) :
    ∃ (out : Arm64.State) (events : List specification.Event),
      specification.scheduled c env events out ∧
      events.length ≤ expandStepBound 32 90 ∧
      c.buffers.stack.bytes = 832 ∧
      specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess c.scope a) ∧
      (out.readReg64 .x0) = 0 ∧ ∃ payload,
        EthLib.Cryptography.Hash.Hkdf.expand key (protocolInfo initiator recipient) 32 = .ok payload ∧
        payload.size = 32 ∧
        EncodedByteList (out.mem) (frame c + 696) ⟨56, 24, payload⟩ := by
  obtain ⟨out, events, ran, budget, after, accesses⟩ := equal.referenceAndSafety c env
  have bound : events.length ≤ expandStepBound 32 90 := by
    change events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size at budget
    simpa only [entry.inputSizes.1, entry.inputSizes.2] using budget
  exact ⟨out, events, ran, bound, c.caller.stack_bytes, after, accesses, entry.output _ _ after.2⟩

end Discv5.Imported.HKDFExpand.ARM64
