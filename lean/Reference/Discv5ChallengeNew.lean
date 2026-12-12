import Reference.Discv5NodeFind
import Reference.Discv5StoreBE
import ImportedProofs.Discv5RandomReference

namespace Discv5.ChallengeNew

abbrev Byte := BitVec 8
abbrev Word := BitVec 64

structure Input where
  sender : Fin 32 → Byte
  endpoint : Fin 32 → Byte
  clock : Word
  nonce : Vector UInt8 12
  nodes : Nat → NodeFind.Slot
  sequence : Nat → Word
  randomKey : Random.Reference.Key
  randomCounter : Word

structure Output where
  sender : Fin 32 → Byte
  endpoint : Fin 32 → Byte
  sent : Word
  clear : List Byte
  randomCounter : Word

/-- Two separate 16-byte draws. A draw consumes one whole SHA-256 block. -/
def draw16 (key : Random.Reference.Key) (counter : Word) : Vector UInt8 16 :=
  Vector.ofFn fun i => Random.Reference.outputByte key counter i.val

def knownSequence (i : Input) : Word :=
  let slot := NodeFind.reference i.nodes (fun n => if h : n < 32 then i.sender ⟨n, h⟩ else 0#8)
  (slot.map i.sequence).getD 0#64

/-- Portable bytes written at offset 72 of a ChallengeSlot. The single
trailing slot padding byte is outside this encoding. -/
def clearBytes (iv : Vector UInt8 16) (nonce : Vector UInt8 12)
    (idNonce : Vector UInt8 16) (sequence : Word) : List Byte :=
  iv.toList.map UInt8.toBitVec ++
  [0x64#8, 0x69#8, 0x73#8, 0x63#8, 0x76#8, 0x35#8, 0#8, 1#8, 1#8] ++
  nonce.toList.map UInt8.toBitVec ++ [0#8, 24#8] ++
  idNonce.toList.map UInt8.toBitVec ++ StoreBE.encode sequence 8

def reference (i : Input) : Output :=
  ⟨i.sender, i.endpoint, i.clock + 1#64,
    clearBytes (draw16 i.randomKey i.randomCounter) i.nonce
      (draw16 i.randomKey (i.randomCounter + 1#64)) (knownSequence i),
    i.randomCounter + 2#64⟩

/-- The returned record depends on the selected sequence, as well as the packet inputs. The random key enters through the two draws. -/
structure SameDisclosedFields (a b : Input) : Prop where
  sender : a.sender = b.sender
  endpoint : a.endpoint = b.endpoint
  clock : a.clock = b.clock
  nonce : a.nonce = b.nonce
  sequence : knownSequence a = knownSequence b
  iv : draw16 a.randomKey a.randomCounter = draw16 b.randomKey b.randomCounter
  idNonce : draw16 a.randomKey (a.randomCounter + 1#64) =
    draw16 b.randomKey (b.randomCounter + 1#64)
  randomCounter : a.randomCounter = b.randomCounter

theorem reference_disclosure {a b : Input} (same : SameDisclosedFields a b) :
    reference a = reference b := by
  unfold reference
  rw [same.iv, same.idNonce, same.sender, same.endpoint, same.clock, same.nonce,
    same.sequence, same.randomCounter]

theorem clearBytes_length (iv : Vector UInt8 16) (nonce : Vector UInt8 12)
    (idNonce : Vector UInt8 16) (sequence : Word) :
    (clearBytes iv nonce idNonce sequence).length = 63 := by
  simp [clearBytes]

end Discv5.ChallengeNew
