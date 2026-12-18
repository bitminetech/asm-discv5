import ImportedProofs.Discv5HKDFExpand.Contract
import Proofs.HKDFSHA256.RISCV64ExpandEqual

namespace Discv5.Imported.HKDFExpand.RISCV64

open Crypto.Baseline Crypto.HMACSHA256 Crypto.HKDFSHA256.RISCV64

abbrev native := (expandPlacedSailTransfer
  (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)).specification

def post {base : BitVec 64} (c : ExpandInvocation base) (out : (Crypto.RISCV64.CPU × Crypto.RISCV64.SailPort.Machine)) : Prop :=
  result (out.1.mem) c.buffers c.prk c.info c.length (out.1.reg 10#5)

def specification : BorrowedNative := withOutput native post

theorem equal : Stateless.Equal specification.requirements :=
  withOutput_equal native post Crypto.HKDFSHA256.RISCV64.hkdf_expand.equal
    (fun c _ result => result_from_native _ c.buffers c.prk c.info c.length _ (result.status) (result.success))

def frame {base : BitVec 64} (c : ExpandInvocation base) : BitVec 64 :=
  c.state.reg 2#5 + 112

theorem derive_keys_expand {base : BitVec 64} {c : ExpandInvocation base}
    {key initiator recipient : ByteArray}
    (entry : Entry (frame c) c.buffers c.prk c.info c.length key initiator recipient)
    (env : specification.Environment c) :
    ∃ (out : (Crypto.RISCV64.CPU × Crypto.RISCV64.SailPort.Machine)) (events : List specification.Event),
      specification.scheduled c env events out ∧
      events.length ≤ expandStepBound 32 90 ∧
      c.buffers.stack.bytes = 928 ∧
      specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess c.scope a) ∧
      (out.1.reg 10#5) = 0 ∧ ∃ payload,
        EthLib.Cryptography.Hash.Hkdf.expand key (protocolInfo initiator recipient) 32 = .ok payload ∧
        payload.size = 32 ∧
        EncodedByteList (out.1.mem) (frame c + 696) ⟨56, 24, payload⟩ := by
  obtain ⟨out, events, ran, budget, after, accesses⟩ := equal.referenceAndSafety c env
  have bound : events.length ≤ expandStepBound 32 90 := by
    change events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size at budget
    simpa only [entry.inputSizes.1, entry.inputSizes.2] using budget
  exact ⟨out, events, ran, bound, congrArg Region.bytes c.caller.stack_eq, after, accesses, entry.output _ _ after.2⟩

end Discv5.Imported.HKDFExpand.RISCV64
