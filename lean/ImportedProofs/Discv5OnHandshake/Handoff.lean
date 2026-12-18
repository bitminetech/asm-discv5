import ImportedProofs.Discv5OnHandshake.OpenBuffers

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open OnMessagePacket (layout_word)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {k : SessionKeys} {m : Memory}

/-- Bridge the AES-GCM output directly to the inbound RLP layout. -/
theorem incoming (valid : l.Valid d) (decoded : Decoded i)
    (encoded : EncodedByteList m l.plaintext.base ⟨1304,24,plaintext i k⟩) :
    HandleMessage.Incoming l m (plaintext i k) 24 := by
  have size := plaintext_size decoded k
  have max := decoded.bounds
  have region := (decrypt_regions valid).destAlign
  have room : l.plaintext.bytes = 1304 := rfl
  refine ⟨⟨⟨region.1,region.2,by omega,layout_word (by omega) ?_⟩,
    Nat.le_refl _,by decide,by omega,layout_word (by decide) encoded.offset,
    layout_word (by omega) encoded.count⟩,?_⟩
  · rw [room,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact encoded.size
  · intro j
    have eq := encoded.bytes j
    change m.read8 (l.plaintext.base + BitVec.ofNat 64 (24+j.val)) =
      (plaintext i k)[j.val]!.toBitVec at eq
    rw [getElem!_pos (plaintext i k) j.val j.isLt] at eq
    exact eq

structure Outcome (l : Layout) (i : Input) (k : SessionKeys) (status : Word) (m : Memory) : Prop where
  status_eq : status = BitVec.ofNat 64 (attempt i k).1
  accepted : authenticated i k → status = 0 ∧ HandleMessage.Incoming l m (plaintext i k) 24
  failure : ¬ authenticated i k → status = 7

theorem outcome {status : Word} (valid : l.Valid d) (decoded : Decoded i)
    (eq : status = BitVec.ofNat 64 (attempt i k).1)
    (output : ∀ bytes, (attempt i k).2 = some bytes →
      EncodedByteList m l.plaintext.base bytes) : Outcome l i k status m := by
  refine ⟨eq,fun ok => ⟨?_,incoming valid decoded ?_⟩,fun bad => ?_⟩
  · rw [eq,opened decoded ok]; rfl
  · apply output
    rw [opened decoded ok]
  · rw [eq,rejected decoded bad]; rfl

end Discv5.OnHandshake
