import Reference.Discv5MessageDecrypt
import Reference.AES128GCMAD

namespace Discv5.MessageDecrypt

open Crypto.Reference

/-- Unmask the exact prefix passed to the pinned AES-CTR reference by packet decoding. -/
def unmask (packet : ByteArray) (localId : EthLib.Base.Bytes32) (ivAvailable : 16 ≤ packet.size) :
    ByteArray :=
  let key : AES128Key := EthLib.Base.readBytes (EthLib.Base.packBytes localId) 0 16 (by simp [EthLib.Base.packBytes, ByteArray.size])
  let iv := EthLib.Base.readBytes packet 0 16 (by omega)
  packet.extract 0 16 ++ aes128CtrXor (aes128Expand key) iv (packet.extract 16 512) .full

/-- Established by the caller that successfully decoded this same packet with its local ID. -/
def MatchingDecode (packet : ByteArray) (header : Header) : Prop :=
  ∃ (localId : EthLib.Base.Bytes32) (ivAvailable : 16 ≤ packet.size),
    DecodedPrefix packet (unmask packet localId ivAvailable) header

def associatedList (header : Header) : ByteList :=
  ⟨536, 24, header.associated⟩

def sealedList (packet : ByteArray) (header : Header) : ByteList :=
  ⟨1304, 24, sealed packet header⟩

theorem MatchingDecode.layouts {packet : ByteArray} {header : Header}
    (matched : MatchingDecode packet header) :
    (associatedList header).WellFormed ∧ (sealedList packet header).WellFormed := by
  obtain ⟨_, _, decoded⟩ := matched
  constructor
  · exact ⟨Nat.le_refl 24, by change 24 % 8 = 0; decide, by change 24 ≤ 536; decide, decoded.associated_bounds.2.1⟩
  · refine ⟨Nat.le_refl 24, by change 24 % 8 = 0; decide, by change 24 ≤ 1304; decide, ?_⟩
    change (sealed packet header).size ≤ 1280
    exact Nat.le_trans decoded.sealed_size.2 (by decide)

/-- Returns the wire result before interpreting the plaintext as an EthLib message. -/
def openMessage (packet : ByteArray) (header : Header) (key : AES128Key) (capacity : Nat) :
    Nat × Option ByteList :=
  if packet.size < header.associated.size ∨ (sealed packet header).size < 17 ∨
      1304 < (sealed packet header).size then
    (7, none)
  else if capacity < 24 + ((sealed packet header).size - 16) then
    (1, none)
  else
    let schedule := aes128Expand key
    let bytes := sealed packet header
    if gcmTagMatches schedule header.nonce bytes header.associated then
      (0, some ⟨capacity, 24, gcmCiphertext schedule header.nonce (gcmEncryptedPayload bytes)⟩)
    else
      (7, none)

def translateStatus (result : Nat × Option ByteList) : Nat × Option ByteList :=
  if result.1 = 3 then (7, result.2) else result

theorem openMessage_callee {packet : ByteArray} {header : Header}
    (key : AES128Key) (capacity : Nat)
    (length : ¬(packet.size < header.associated.size ∨ (sealed packet header).size < 17 ∨
      1304 < (sealed packet header).size)) :
    openMessage packet header key capacity =
      translateStatus (gcmAD key header.nonce (sealedList packet header) (associatedList header) capacity) := by
  have tag : ¬(sealed packet header).size < 16 := by
    intro short
    exact length (.inr (.inl (by omega)))
  simp only [openMessage, if_neg length, gcmAD, sealedList, associatedList, if_neg tag]
  unfold translateStatus
  split
  · rfl
  · split <;> rfl

theorem translateStatus_success (result : Nat × Option ByteList) :
    (translateStatus result).1 = 0 ↔ result.1 = 0 := by
  unfold translateStatus
  split
  · rename_i fail
    simp only [fail, Nat.reduceEqDiff]
  · rfl

theorem call_success_public {packet₁ packet₂ : ByteArray} {header₁ header₂ : Header}
    {key₁ key₂ : AES128Key} {capacity₁ capacity₂ : Nat}
    (decoded₁ : MatchingDecode packet₁ header₁) (decoded₂ : MatchingDecode packet₂ header₂)
    (enough₁ : 17 ≤ (sealed packet₁ header₁).size)
    (enough₂ : 17 ≤ (sealed packet₂ header₂).size)
    (publicResult : (openMessage packet₁ header₁ key₁ capacity₁).1 = 0 ↔
      (openMessage packet₂ header₂ key₂ capacity₂).1 = 0) :
    (gcmAD key₁ header₁.nonce (sealedList packet₁ header₁) (associatedList header₁) capacity₁).1 = 0 ↔
      (gcmAD key₂ header₂.nonce (sealedList packet₂ header₂) (associatedList header₂) capacity₂).1 = 0 := by
  obtain ⟨_, _, prefix₁⟩ := decoded₁
  obtain ⟨_, _, prefix₂⟩ := decoded₂
  have check {packet clear header} (d : DecodedPrefix packet clear header)
      (enough : 17 ≤ (sealed packet header).size) :
      ¬(packet.size < header.associated.size ∨ (sealed packet header).size < 17 ∨
        1304 < (sealed packet header).size) :=
    fun bad => bad.elim (Nat.not_lt_of_ge d.associated_bounds.2.2)
      (fun rest => rest.elim (Nat.not_lt_of_ge enough) d.long_unreachable)
  rw [openMessage_callee _ _ (check prefix₁ enough₁), openMessage_callee _ _ (check prefix₂ enough₂),
    translateStatus_success, translateStatus_success] at publicResult
  exact publicResult

theorem openMessage_short {packet : ByteArray} {header : Header}
    (key : AES128Key) (capacity : Nat) (short : (sealed packet header).size < 17) :
    openMessage packet header key capacity = (7, none) := by
  simp only [openMessage, if_pos (Or.inr (Or.inl short))]

theorem openMessage_long {packet : ByteArray} {header : Header}
    (key : AES128Key) (capacity : Nat) (long : 1304 < (sealed packet header).size) :
    openMessage packet header key capacity = (7, none) := by
  simp only [openMessage, if_pos (Or.inr (Or.inr long))]

theorem openMessage_undersized {packet : ByteArray} {header : Header}
    (key : AES128Key) (capacity : Nat) (matched : MatchingDecode packet header)
    (length : 17 ≤ (sealed packet header).size)
    (small : capacity < 24 + ((sealed packet header).size - 16)) :
    openMessage packet header key capacity = (1, none) := by
  obtain ⟨_, _, decoded⟩ := matched
  have guard : ¬(packet.size < header.associated.size ∨ (sealed packet header).size < 17 ∨
      1304 < (sealed packet header).size) :=
    fun bad => bad.elim (Nat.not_lt_of_ge decoded.associated_bounds.2.2)
      (fun rest => rest.elim (Nat.not_lt_of_ge length) decoded.long_unreachable)
  simp only [openMessage, if_neg guard, if_pos small]

theorem MatchingDecode.valid_sealed_guard {packet : ByteArray} {header : Header}
    (matched : MatchingDecode packet header) (length : 17 ≤ (sealed packet header).size) :
    ¬(packet.size < header.associated.size ∨ (sealed packet header).size < 17 ∨
      1304 < (sealed packet header).size) := by
  obtain ⟨_, _, decoded⟩ := matched
  exact fun bad => bad.elim (Nat.not_lt_of_ge decoded.associated_bounds.2.2)
    (fun rest => rest.elim (Nat.not_lt_of_ge length) decoded.long_unreachable)

theorem openMessage_rejected {packet : ByteArray} {header : Header} (key : AES128Key)
    (capacity : Nat) (matched : MatchingDecode packet header)
    (length : 17 ≤ (sealed packet header).size)
    (room : 24 + ((sealed packet header).size - 16) ≤ capacity)
    (tag : ¬ gcmTagMatches (aes128Expand key) header.nonce (sealed packet header) header.associated) :
    openMessage packet header key capacity = (7, none) := by
  simp only [openMessage, if_neg (matched.valid_sealed_guard length),
    if_neg (Nat.not_lt_of_ge room), if_neg tag]

theorem openMessage_accepted {packet : ByteArray} {header : Header} (key : AES128Key)
    (capacity : Nat) (matched : MatchingDecode packet header)
    (length : 17 ≤ (sealed packet header).size)
    (room : 24 + ((sealed packet header).size - 16) ≤ capacity)
    (tag : gcmTagMatches (aes128Expand key) header.nonce (sealed packet header) header.associated) :
    openMessage packet header key capacity =
      (0, some ⟨capacity, 24, gcmCiphertext (aes128Expand key) header.nonce
        (gcmEncryptedPayload (sealed packet header))⟩) := by
  simp only [openMessage, if_neg (matched.valid_sealed_guard length),
    if_neg (Nat.not_lt_of_ge room), if_pos tag]

/-- The typed consumer runs the pinned codec on exactly the bytes released by authentication. -/
def openTypedMessage (packet : ByteArray) (header : Header) (key : AES128Key) (capacity : Nat) :=
  (openMessage packet header key capacity).2.map (fun output => decodePlaintext output.bytes)

theorem openTypedMessage_eq {packet : ByteArray} {header : Header} {key capacity output}
    (opened : openMessage packet header key capacity = (0, some output)) :
    openTypedMessage packet header key capacity =
      some (EthLib.Networking.Discv5.Message.decode output.bytes) := by
  rw [openTypedMessage, opened]
  rfl

end Discv5.MessageDecrypt
