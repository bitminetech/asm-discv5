import ImportedProofs.Secp256k1Sign.WrapperInput
import Proofs.Discv5IDVerifyOctets

namespace Discv5.IDSign
open Arm64 (Memory)
open AES128GHASH.RV64 (octets)
open Discv5.IDVerify (octets_take octets_drop)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)

abbrev Address := BitVec 64

/-- Facts obtained from a single copy with its permitted writes confined to
    the next field. The stack bytes below that field are already initialized. -/
structure AppendField (m n : Memory) (p : Address) (prior count : Nat) (data : List UInt8) : Prop where
  earlier : ∀ j < prior, n.cells (p + BitVec.ofNat 64 j) = m.cells (p + BitVec.ofNat 64 j)
  copied : octets n (p + BitVec.ofNat 64 prior) count = data

theorem AppendField.extend {m n p a b bytes} (h : AppendField m n p a b bytes) :
    octets n p (a + b) = octets m p a ++ bytes := by
  have same : octets n p a = octets m p a := by
    simp only [octets]
    apply List.map_congr_left
    intro i hi
    simp only [Memory.read8,h.earlier i (List.mem_range.mp hi)]
  have both := List.take_append_drop a (octets n p (a + b))
  rw [octets_take _ _ _ _ (by omega),octets_drop,Nat.add_sub_cancel_left,h.copied,same] at both
  exact both.symm

structure Copies (m : Memory) (p : Address) (x : Input) : Prop where
  fields : ∃ a b c : Memory,
    octets a p 27 = "discovery v5 identity proof".toUTF8.data.toList ∧
    AppendField a b p 27 63 x.challenge.toList ∧
    AppendField b c p 90 33 x.ephemeralKey.toList ∧
    AppendField c m p 123 32 x.destination.toList

theorem Copies.message {m p x} (h : Copies m p x) :
    octets m p 155 = x.preimage.data.toList := by
  obtain ⟨a,b,c,domain,challenge,ephemeral,destination⟩ := h.fields
  have firstPart : octets b p 90 = _ := challenge.extend
  have middle : octets c p 123 = _ := ephemeral.extend
  have all : octets m p 155 = _ := destination.extend
  rw [all,middle,firstPart,domain]
  simp [Input.preimage,ByteArray.data_append,Vector.toList]

theorem Copies.preimage {m p x} (h : Copies m p x) {payload : ByteArray}
    (loaded : payload.data.toList = octets m p 155) : payload = x.preimage :=
  ByteArray.ext (Array.toList_inj.mp (loaded.trans h.message))

theorem Copies.ready {m p x} (h : Copies m p x) {payload : ByteArray}
    (loaded : payload.data.toList = octets m p 155) {out key dest}
    (secret : octets out key 32 = x.privateKey.toList)
    (hash : octets out dest 32 = (Crypto.Reference.digest payload).toList) :
    AtSigner out key dest x := by
  rw [h.preimage loaded] at hash
  exact ⟨secret,hash⟩

open Crypto.ARM64.Imported (memoryBytes32)

theorem digest_octets {m : Memory} {p : BitVec 64} {digest : Vector UInt8 32}
    (known : memoryBytes32 m p = digest.map UInt8.toBitVec) :
    octets m p 32 = digest.toList := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    have fit : i < 32 := by simpa using hj
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) known
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets, byte, UInt8.ofBitVec_toBitVec]


end Discv5.IDSign
