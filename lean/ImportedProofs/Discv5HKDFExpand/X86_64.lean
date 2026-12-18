import ImportedProofs.Discv5HKDFExpand.Contract
import Proofs.HKDFSHA256.X86ExpandEqual

namespace Discv5.Imported.HKDFExpand.X86_64

open Crypto.Baseline Crypto.HMACSHA256 Crypto.HKDFSHA256.X86_64

abbrev native := expandSpecification

def post {base : BitVec 64} (c : ExpandInvocation base) (out : X86.Cpu) : Prop :=
  result (Crypto.X86_64.byteView out.mem) c.buffers c.prk c.info c.length (out.regs.get .rax)

def specification : BorrowedNative := withOutput native post

theorem equal : Stateless.Equal specification.requirements :=
  withOutput_equal native post Crypto.HKDFSHA256.X86_64.hkdf_expand.equal
    (fun c _ result => result_from_native _ c.buffers c.prk c.info c.length _ (result.1.status) (result.1.success))

def frame {base : BitVec 64} (c : ExpandInvocation base) : BitVec 64 :=
  c.state.regs.get .rsp + 8

theorem derive_keys_expand {base : BitVec 64} {c : ExpandInvocation base}
    {key initiator recipient : ByteArray}
    (entry : Entry (frame c) c.buffers c.prk c.info c.length key initiator recipient)
    (env : specification.Environment c) :
    ∃ (out : X86.Cpu) (events : List specification.Event),
      specification.scheduled c env events out ∧
      events.length ≤ expandStepBound 32 90 ∧
      c.buffers.stack.bytes = 864 ∧
      specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess c.scope a) ∧
      (out.regs.get .rax) = 0 ∧ ∃ payload,
        EthLib.Cryptography.Hash.Hkdf.expand key (protocolInfo initiator recipient) 32 = .ok payload ∧
        payload.size = 32 ∧
        EncodedByteList (Crypto.X86_64.byteView out.mem) (frame c + 696) ⟨56, 24, payload⟩ := by
  obtain ⟨out, events, ran, budget, after, accesses⟩ := equal.referenceAndSafety c env
  have bound : events.length ≤ expandStepBound 32 90 := by
    change events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size at budget
    simpa only [entry.inputSizes.1, entry.inputSizes.2] using budget
  exact ⟨out, events, ran, bound, c.caller.stack_bytes, after, accesses, entry.output _ _ after.2⟩

end Discv5.Imported.HKDFExpand.X86_64
