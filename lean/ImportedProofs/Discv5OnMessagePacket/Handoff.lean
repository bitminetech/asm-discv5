import ImportedProofs.Discv5OnMessagePacket.ChildStack
import ImportedProofs.Discv5HandleMessage.Plain

namespace Discv5.OnMessagePacket
open Arm64 (Memory)
open SendMessage (Layout)
open Crypto.HMACSHA256 (EncodedByteList)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {k : Nat} {m : Memory}

/-- Read an individual byte of a decoded little-endian word. -/
theorem word_byte (m : Memory) (a : Word) (j : Fin 8) :
    (m.read64 a).extractLsb' (8 * j.val) 8 = m.read8 (a + BitVec.ofNat 64 j.val) := by
  obtain ⟨j,hj⟩ := j
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  interval_cases j <;> interval_cases b <;>
    simp only [Memory.read64,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
  all_goals simp (config := {decide := true})

theorem layout_word {a : Word} {off n : Nat} (fits : n < 2^64)
    (read : m.read64 (a + BitVec.ofNat 64 off) = BitVec.ofNat 64 n) :
    Rlp.Layout.WordAt m.read8 a off n := by
  refine ⟨fits,fun j => ?_⟩
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← word_byte m _ j,read,
    BitVec.extractLsb',BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,
    Nat.shiftRight_eq_div_pow,Nat.pow_mul]

/-- Bridge the AES-GCM output directly to the inbound RLP layout. -/
theorem incoming (valid : l.Valid d) (hit : session i = some k)
    (decoded : Decoded i) (auth : authenticated i k)
    (encoded : EncodedByteList m l.plaintext.base ⟨1304,24,plaintext i k⟩) :
    HandleMessage.Incoming l m (plaintext i k) 24 := by
  have size := (payload decoded auth).2.1
  have region := (decrypt_regions valid hit).destAlign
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

structure Outcome (l : Layout) (i : Input) (k : Nat) (status : Word) (m : Memory) : Prop where
  status_eq : status = BitVec.ofNat 64 (attempt i k).1
  accepted : authenticated i k → status = 0 ∧ HandleMessage.Incoming l m (plaintext i k) 24
  failure : ¬ authenticated i k → status = 7

theorem outcome {status : Word} (valid : l.Valid d) (hit : session i = some k)
    (decoded : Decoded i)
    (eq : status = BitVec.ofNat 64 (attempt i k).1)
    (output : ∀ bytes, (attempt i k).2 = some bytes →
      EncodedByteList m l.plaintext.base bytes) : Outcome l i k status m := by
  refine ⟨eq,fun ok => ⟨?_,incoming valid hit decoded ok ?_⟩,fun bad => ?_⟩
  · rw [eq,opened decoded ok]; rfl
  · apply output
    rw [opened decoded ok]
  · rw [eq,rejected decoded bad]; rfl

end Discv5.OnMessagePacket
