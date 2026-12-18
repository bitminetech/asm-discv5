import Proofs.HKDFSHA256.ExpandContract

namespace Discv5.Imported.HKDFExpand

open Crypto.Baseline Crypto.Reference Crypto.HKDFSHA256 Crypto.HMACSHA256
open EthLib.Cryptography.Hash

/-- Wire context for key agreement, with its two ordered node IDs. -/
def protocolInfo (initiator recipient : ByteArray) : ByteArray :=
  "discovery v5 key agreement".toUTF8 ++ initiator ++ recipient

def prkDescriptor (prk : ByteArray) : ByteList := ⟨56, 24, prk⟩
def infoDescriptor (info : ByteArray) : ByteList := ⟨120, 24, info⟩

theorem protocolInfo_size (initiator recipient : ByteArray)
    (initiatorSize : initiator.size = 32) (recipientSize : recipient.size = 32) :
    (protocolInfo initiator recipient).size = 90 := by
  simp [protocolInfo, ByteArray.size_append, initiatorSize, recipientSize]
  decide

theorem prkDescriptor_layout (prk : ByteArray) (size : prk.size = 32) :
    (prkDescriptor prk).WellFormed := by
  simp [prkDescriptor, ByteList.WellFormed, size]

theorem infoDescriptor_layout (info : ByteArray) (size : info.size = 90) :
    (infoDescriptor info).WellFormed := by
  simp [infoDescriptor, ByteList.WellFormed, size]

/-- Status has priority over capacities when the requested length exceeds
RFC 5869's 255-block limit. A short header-valid workspace or output is
accepted and reported as status one. -/
def status (info : ByteArray) (length scratch output : Nat) : BitVec 64 :=
  if 8160 < length then 2 else
  if scratch < 129 + info.size ∨ output < 24 + length then 1 else 0

theorem status_agrees (prk info : ByteList) (length scratch output : Nat) :
    BitVec.ofNat 64 (hkdfExpand prk info length scratch output).status =
      status info.bytes length scratch output := by
  unfold hkdfExpand status hkdfMaxLength hkdfExpandScratchRequired hkdfExpandOutputRequired
  change BitVec.ofNat 64 (if 8160 < length then HkdfExpandResult.lengthTooLarge else
    if scratch < 129 + info.bytes.size ∨ output < 24 + length then HkdfExpandResult.bufferTooSmall
    else _).status = _
  split
  · rfl
  · split <;> rfl

def result (mem : Arm64.Memory) (b : ExpandBuffers) (prk info : ByteList)
    (length : Nat) (returned : BitVec 64) : Prop :=
  returned = status info.bytes length b.scratch.bytes b.output.bytes ∧
  (returned = 0 →
    EncodedByteList mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩)

theorem result_from_native (mem : Arm64.Memory) (b : ExpandBuffers) (prk info : ByteList)
    (length : Nat) (returned : BitVec 64)
    (nativeStatus : returned = BitVec.ofNat 64
      (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status)
    (nativeSuccess : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
      EncodedByteList mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩) :
    result mem b prk info length returned := by
  refine ⟨nativeStatus.trans (status_agrees ..), ?_⟩
  intro st
  apply nativeSuccess
  unfold hkdfExpand at nativeStatus ⊢
  split at nativeStatus
  · simp [HkdfExpandResult.status, st] at nativeStatus
  · split at nativeStatus
    · simp [HkdfExpandResult.status, st] at nativeStatus
    · rename_i h₁ h₂
      simp [h₁, h₂, HkdfExpandResult.status]

/-- Memory extents at the Expand instruction, in the common caller-frame coordinates.
The caller's prefix and each ID remain independently symbolic. -/
structure Entry (frame : Address) (b : ExpandBuffers) (prk info : ByteList) (length : Nat)
    (key initiator recipient : ByteArray) : Prop where
  keySize : key.size = 32
  initiatorSize : initiator.size = 32
  recipientSize : recipient.size = 32
  prkLayout : prk = prkDescriptor key
  infoLayout : info = infoDescriptor (protocolInfo initiator recipient)
  lengthEq : length = 32
  prkRegion : b.prk = ⟨frame + 288, 56⟩
  infoRegion : b.info = ⟨frame + 344, 120⟩
  lengthAddress : b.length = frame + 464
  scratchRegion : b.scratch = ⟨frame + 472, 224⟩
  outputRegion : b.output = ⟨frame + 696, 56⟩

theorem Entry.inputSizes {frame b prk info length key initiator recipient}
    (entry : Entry frame b prk info length key initiator recipient) :
    prk.bytes.size = 32 ∧ info.bytes.size = 90 := by
  rw [entry.prkLayout, entry.infoLayout]
  exact ⟨entry.keySize, protocolInfo_size _ _ entry.initiatorSize entry.recipientSize⟩

theorem Entry.output {frame b prk info length key initiator recipient}
    (entry : Entry frame b prk info length key initiator recipient)
    (mem returned) (post : result mem b prk info length returned) :
    returned = 0 ∧ ∃ payload,
      Hkdf.expand key (protocolInfo initiator recipient) 32 = .ok payload ∧
      payload.size = 32 ∧ EncodedByteList mem (frame + 696) ⟨56, 24, payload⟩ := by
  have infoSize := protocolInfo_size initiator recipient entry.initiatorSize entry.recipientSize
  have zero : returned = 0 := by
    rw [post.1, entry.lengthEq, entry.infoLayout, entry.scratchRegion, entry.outputRegion]
    unfold status
    change (if 8160 < 32 then 2 else if 224 < 129 + (protocolInfo initiator recipient).size ∨ 56 < 24 + 32
      then 1 else 0) = _
    simp [infoSize]
  refine ⟨zero, hkdfExpandBytes key (protocolInfo initiator recipient) 32, ?_, by simp, ?_⟩
  · exact hkdfExpand_ethlib _ _ _ (by rw [entry.keySize]) (by decide)
  · simpa only [entry.outputRegion, entry.prkLayout, entry.infoLayout, entry.lengthEq,
      prkDescriptor, infoDescriptor] using post.2 zero

end Discv5.Imported.HKDFExpand
