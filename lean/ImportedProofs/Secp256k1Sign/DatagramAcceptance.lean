import ImportedProofs.Secp256k1Sign.DatagramSlices

namespace Discv5.OnDatagram

open PacketDecode (authSize)
open MessageDecrypt (DecodedPrefix unmask)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

variable {i : Input} {h : PacketDecode.Header} {p : List UInt8} {clear : ByteArray}

theorem Clear.auth_byte (c : Clear h p clear) (n : Nat) (fit : n < (bodyBytes p).length) :
    clear[16+(23+n)]! = (bodyBytes p)[n]! := by
  rw [getElem!_pos (bodyBytes p) n fit]
  simp only [bodyBytes,List.length_take,List.length_drop] at fit
  rw [c.byte _ (by omega),getElem!_pos p (23+n) (by omega)]
  simp only [bodyBytes,List.getElem_take,List.getElem_drop]

theorem Clear.flag (c : Clear h p clear) (w : Wire i h p) :
    clear[24]! = p[8]! := c.byte 8 (by have := w.size.1; omega)

theorem Clear.accepted (c : Clear h p clear) (w : Wire i h p) :
    DecodedPrefix i.packet clear (opening h) := by
  have enough := w.size.1
  have size := c.size
  have extent := w.payload
  have static : 39 ≤ clear.size := by omega
  refine ⟨w.range.1,w.range.2,static,?_,?_,?_,?_,?_,?_,?_,c.nonce w _⟩
  · apply byte_eq
    exact (c.field 0 6).trans (by rw [List.drop_zero,w.protocol]; rfl)
  · have a : clear[22]! = p[6]! := c.byte 6 (by omega)
    have b : clear[23]! = p[7]! := c.byte 7 (by omega)
    by_cases nz : clear[22]! = 0
    · right
      intro eq
      apply w.version
      rw [pair_at _ _ (by omega),← a,← b,nz,eq]
    exact .inl nz
  · rw [c.width w]; exact w.fits
  · rw [c.width w]; exact w.limit
  · rw [c.width w]; omega
  · rw [c.width w,c.flag w,← w.body_length]
    have alt := w.shape
    cases kind : h.authdata <;> rw [kind,AuthShape] at alt
    · exact .inl ⟨alt.1,alt.2.1,w.minimum (by rw [alt.1]; decide)⟩
    · exact .inr (.inl alt)
    · obtain ⟨f,lo,hi,sig,key,_⟩ := alt
      exact .inr (.inr ⟨f,lo,hi,(c.auth_byte 32 (by omega)).trans sig,
        (c.auth_byte 33 (by omega)).trans key⟩)
  · rw [c.width w]; exact c.associated w

theorem Wire.opened (w : Wire i h p) (fit : 16 ≤ i.packet.size) :
    DecodedPrefix i.packet (unmask i.packet i.node fit) (opening h) :=
  Clear.accepted ⟨w.unmasked fit⟩ w

theorem matching {d : Delivery} (yes : reference i = some d) :
    MessageDecrypt.MatchingDecode d.packet (opening d.header) := by
  obtain ⟨decoded,_,packet⟩ := (delivery i d).mp yes
  have w := wire_of_decode (i := i) decoded
  have fit : 16 ≤ i.packet.size := by have := w.range; omega
  rw [packet]
  exact ⟨i.node,fit,w.opened fit⟩

end Discv5.OnDatagram
