import ImportedProofs.Secp256k1Sign.DatagramEncrypted
import Reference.Discv5OnWhoareyou

namespace Discv5.OnDatagram

open SendMessage (Layout)
open RequestFind (search qualifies nonceSize)
open OnWhoareyou (slots remoteSequence)

set_option maxHeartbeats 3200000
set_option maxRecDepth 36000

variable {b : Buffers} {i : Input} {d : Delivery} {m : Arm64.Memory} {l : Layout}
  {nonce seq}

theorem who_length (yes : reference i = some d)
    (tag : d.header.authdata = .whoareyou nonce seq) :
    (opening d.header).associated.size = 63 := by
  have w := wire_of_decode (i := i) ((delivery i d).mp yes).1
  have shape := w.shape
  rw [tag,AuthShape,w.body_length] at shape
  have size := w.payload
  change d.header.associated.toArray.size = 63
  rw [w.aad,List.size_toArray,List.length_append,Vector.length_toList,List.length_take]
  omega

theorem search_same {f g : Nat → BitVec 8} (same : ∀ j < nonceSize, f j = g j)
    (table : Nat → RequestFind.Slot) (start n : Nat) :
    search table f start n = search table g start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have matchNonce : qualifies f (table start) = qualifies g (table start) := by
      unfold qualifies Reference.byteEqual
      have h : (List.range nonceSize).all (fun j => (table start).nonce j == f j) =
          (List.range nonceSize).all (fun j => (table start).nonce j == g j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true,List.mem_range]
        exact ⟨fun p j hj => by rw [← same j hj];exact p j hj,
          fun p j hj => by rw [same j hj];exact p j hj⟩
      rw [h]
    rw [search,search,matchNonce,ih]

def whoInput (l : Layout) (m : Arm64.Memory) (send : SendMessage.Input) : OnWhoareyou.Input :=
  ⟨m,l,send⟩

/-- The nonce in the static header selects the earliest live request.
    The peer for the response is taken from that request. -/
theorem Delivered.lookup (h : Delivered b i d m) (work : l.scratch.base = b.scratch)
    (send : SendMessage.Input) :
    OnWhoareyou.find (whoInput l m send) =
      RequestFind.reference (slots (whoInput l m send)) (fun j => d.header.nonce.toArray[j]!.toBitVec) := by
  apply search_same
  intro j hj
  change m.read8 (l.scratch.base+152+BitVec.ofNat 64 j) = _
  rw [work,h.nonce ⟨j,hj⟩,getElem!_pos _ j (by simpa using hj)]
  rfl

theorem Delivered.sequence (h : Delivered b i d m) (work : l.scratch.base = b.scratch)
    (send : SendMessage.Input) (tag : d.header.authdata = .whoareyou nonce seq) :
    remoteSequence (whoInput l m send) = seq.toBitVec := by
  have auth := h.header.auth
  rw [tag,AuthBytes,BitVec.add_assoc b.scratch 136 88] at auth
  change m.read64 (l.scratch.base+224) = _
  rw [work]
  exact auth.2

theorem Delivered.who_challenge (h : Delivered b i d m) (work : l.scratch.base = b.scratch)
    (send : SendMessage.Input) (tag : d.header.authdata = .whoareyou nonce seq) :
    OnWhoareyou.challenge (whoInput l m send) =
      Vector.ofFn (fun j : Fin 63 => (opening d.header).associated[j.val]!) := by
  apply Vector.ext
  intro j hj
  have fit : j < (opening d.header).associated.size := by rw [who_length h.selected tag];exact hj
  have byte := h.header.associated.bytes ⟨j,fit⟩
  change m.read8 (b.scratch+136+528+BitVec.ofNat 64 (24+j)) =
    (opening d.header).associated[j]!.toBitVec at byte
  rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc b.scratch,BitVec.add_assoc b.scratch] at byte
  change m.read8 (b.scratch+688+BitVec.ofNat 64 j) = _ at byte
  simp only [OnWhoareyou.challenge,OnWhoareyou.read,whoInput,Vector.getElem_ofFn,work,byte]

end Discv5.OnDatagram
