import ImportedProofs.Discv5PacketDecode.X86_64.DecodeStart
import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedSchedule
import ImportedProofs.Discv5PacketDecode.X86_64.AuthDispatchStage
import ImportedProofs.Discv5PacketDecode.X86_64.AuthStage
import Reference.Discv5PacketDecodeLayout

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64 (byteView)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem handshake_sizes {bytes : List UInt8} (n : 34 ≤ bytes.length) :
    bytes.drop 32 = bytes[32]'(by omega) :: bytes[33]'(by omega) :: bytes.drop 34 := by
  apply List.ext_get
  · simp only [List.length_drop, List.length_cons]; omega
  · intro i left right
    change (bytes.drop 32)[i]'left = (_ :: _ :: bytes.drop 34)[i]'right
    rw [List.getElem_drop]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_drop]
        have eq : 32 + i.succ.succ = 34 + i := by omega
        simp only [eq]

private theorem flag_of_auth {flag : UInt8} {bytes : List UInt8} {auth : Authdata}
    (decoded : v4Auth flag bytes = some auth) : auth.flag = flag := by
  by_cases z : flag = 0
  · rw [z, v4_message] at decoded
    cases tracked : Authdata.vectorOf 32 bytes with
    | none => simp [tracked] at decoded
    | some id =>
      have eq : some (Authdata.message id) = some auth := by simpa [tracked] using decoded
      cases Option.some.inj eq
      exact z.symm
  · by_cases o : flag = 1
    · rw [o, v4_challenge] at decoded
      split at decoded
      · cases tracked : Authdata.vectorOf 16 (bytes.take 16) with
        | none => simp [tracked] at decoded
        | some nonce =>
          have eq : some (.whoareyou nonce (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (bytes.drop 16)))) = some auth :=
            by simpa [tracked] using decoded
          cases Option.some.inj eq
          exact o.symm
      · contradiction
    · by_cases h : flag = 2
      · by_cases width : bytes.length < 34
        · rw [h, handshake_short bytes width] at decoded; contradiction
        · rw [h, v4_handshake _ _ _ _ (handshake_sizes (Nat.le_of_not_gt width))] at decoded
          split at decoded
          · cases tracked : Authdata.vectorOf 32 (bytes.take 32) with
            | none => simp [tracked] at decoded
            | some id =>
              simp only [tracked, Option.map_some, Option.some.injEq] at decoded
              rw [← decoded]
              exact h.symm
          · contradiction
      · rw [v4_unknown flag bytes ⟨z, o, h⟩] at decoded
        contradiction

def decodedHeader (packet : ByteList) (node : NodeId) (iv : Block) (nonce : Vector UInt8 12)
    (auth : Authdata) : Header :=
  ⟨iv, nonce, auth, iv.toList ++ (clearBytes packet node iv).take
    (23 + authSize (clearBytes packet node iv))⟩

theorem Entry.decoded_header_fields {p : Program} {a : Authority}
    {initial envelope associated dispatched authenticated final : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} {nonce : Vector UInt8 12} {auth : Authdata}
    (entry : Entry p a initial packet node)
    (nonceBytes : Bytes envelope.mem (initial.regs.rdx + 16#64) nonce.toList)
    (ready : AssociatedReady p initial associated packet node iv)
    (associatedFrame : ∀ x, (headerSlice initial 0 40).Contains x → associated.mem.read x = envelope.mem.read x)
    (dispatchFrame : ∀ x, (p.scope initial packet.size).protected x →
      ¬(headerSlice initial 200 24).Contains x → dispatched.mem.read x = associated.mem.read x)
    (result : AuthResult p initial authenticated packet
      (v4Auth (clearFlag packet node iv) (authBytes packet node iv)))
    (authFrame : ProtectedCopyFrame p initial packet dispatched.mem authenticated.mem 40 488)
    (finishes : KeepsBorrowed (p.scope initial packet.size) authenticated.mem.read final.mem.read)
    (accepted : v4Auth (clearFlag packet node iv) (authBytes packet node iv) = some auth) :
    HeaderEncoding final.mem initial.regs.rdx (decodedHeader packet node iv nonce auth) := by
  have headerInside {off n : Nat} (fits : off + n ≤ 1064) {x : Val}
      (h : (headerSlice initial off n).Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced fits x h
  have ownHeader (x : Val) (h : (headerRegion initial).Contains x) :
      (p.scope initial packet.size).protected x := .inr (.inl h)
  have avoidsSlot (x : Val) (h : (headerRegion initial).Contains x) : ¬(childSlot initial).Contains x :=
    fun q => entry.stackHeader x ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by simp [stackRegion]) x q, h⟩
  have retained (x : Val) (h : (headerRegion initial).Contains x)
      (dispatchOutside : ¬(headerSlice initial 200 24).Contains x)
      (authOutside : ¬(headerSlice initial 40 488).Contains x) :
      final.mem.read x = associated.mem.read x :=
    (finishes x (ownHeader x h)).trans ((authFrame x (ownHeader x h) authOutside (avoidsSlot x h)).trans
      (dispatchFrame x (ownHeader x h) dispatchOutside))
  have lower (x : Val) (h : (headerSlice initial 0 40).Contains x) :
      final.mem.read x = associated.mem.read x :=
    retained x (headerInside (by decide) h)
      (fun q => regionSlices_disjoint _ 0 40 200 24 entry.headerPlaced (by simp) (by simp [headerRegion]) x ⟨h, q⟩)
      (fun q => regionSlices_disjoint _ 0 40 40 488 entry.headerPlaced (by simp) (by simp [headerRegion]) x ⟨h, q⟩)
  have lowValid : (headerSlice initial 0 40).Valid :=
    regionSlice_valid _ _ _ entry.headerPlaced (by simp [headerRegion])
  have lowBase : (headerSlice initial 0 40).base = initial.regs.rdx := by
    simp [headerSlice, Crypto.HMACSHA256.regionSlice, headerRegion]
  have nonceRetained (x : Val) (h : (headerSlice initial 0 40).Contains x) :
      final.mem.read x = envelope.mem.read x := by
    exact (lower x h).trans (associatedFrame x h)
  have ivValue := bytes_agree lowValid lower 0 (bytes := iv.toList)
    (by simp [Vector.length_toList, headerSlice, Crypto.HMACSHA256.regionSlice]) (by simpa only [lowBase, BitVec.add_zero] using ready.ivBytes)
  have nonceValue := bytes_agree lowValid nonceRetained 16 (bytes := nonce.toList)
    (by simp [Vector.length_toList, headerSlice, Crypto.HMACSHA256.regionSlice]) (by simpa only [lowBase] using nonceBytes)
  have flagWord := region_word_agrees lowValid lower 32 (by simp [headerSlice, Crypto.HMACSHA256.regionSlice])
  have rawFlag := flag_of_auth accepted
  obtain ⟨encodedAuth, empty⟩ := result.encoding auth accepted
  have headerHeld (x : Val) (h : (headerRegion initial).Contains x) :
      final.mem.read x = authenticated.mem.read x := finishes x (ownHeader x h)
  have rb {off : Nat} {bytes : List UInt8} (fit : off + bytes.length ≤ 1064)
      (data : Bytes authenticated.mem (initial.regs.rdx + BitVec.ofNat 64 off) bytes) :
      Bytes final.mem (initial.regs.rdx + BitVec.ofNat 64 off) bytes :=
    bytes_agree entry.headerPlaced headerHeld off fit data
  have record {bytes : ByteArray} (cap : bytes.size ≤ 300)
      (data : EncodedByteList (byteView authenticated.mem) (initial.regs.rdx + 200#64) ⟨324, 24, bytes⟩) :
      EncodedByteList (byteView final.mem) (initial.regs.rdx + 200#64) ⟨324, 24, bytes⟩ :=
    encoded_agree entry.headerPlaced headerHeld 200
      (by exact ⟨by change 24 ≤ 24; decide, by change 24 % 8 = 0; decide, by change 24 ≤ 324; decide, cap⟩) (by simp [headerRegion]) data
  have shape : ∀ id sig key body, auth = .handshake id sig key body →
      sig.size = 64 ∧ key.size = 33 ∧ body.size ≤ 300 := by
    intro id sig key body isHandshake
    have decoded : v4Auth (clearFlag packet node iv) (authBytes packet node iv) =
        some (.handshake id sig key body) := isHandshake ▸ accepted
    unfold v4Auth at decoded
    generalize (Authdata.decode (clearFlag packet node iv) (authBytes packet node iv)).toOption = parsed at decoded
    cases parsed with
    | none => contradiction
    | some v =>
      cases v with
      | message => simp at decoded
      | whoareyou => simp at decoded
      | handshake peerId signature ephemeral record =>
        by_cases bad : signature.size ≠ 64 ∨ ephemeral.size ≠ 33 ∨ 300 < record.size
        · simp [bad] at decoded
        · simp only [Option.bind_some, if_neg bad, Option.some.injEq] at decoded
          cases decoded
          omega
  have pair : authEncoding final.mem initial.regs.rdx auth ∧ emptyRecord final.mem initial.regs.rdx auth := by
    cases auth with
    | message id =>
      exact ⟨rb (off := 40) (by simp) encodedAuth, record (by simp) empty⟩
    | whoareyou nonce seq =>
      exact ⟨⟨rb (off := 72) (by simp) encodedAuth.1,
        (region_word_agrees entry.headerPlaced headerHeld 88 (by simp [headerRegion])).trans encodedAuth.2⟩,
        record (by simp) empty⟩
    | handshake id sig key body =>
      obtain ⟨sigSize, keySize, cap⟩ := shape id sig key body rfl
      exact ⟨⟨rb (off := 40) (by simp) encodedAuth.1,
        rb (off := 96) (by simpa only [Array.length_toList, show sig.data.size = 64 from sigSize] using (show 96 + 64 ≤ 1064 by decide)) encodedAuth.2.1,
        rb (off := 160) (by simpa only [Array.length_toList, show key.data.size = 33 from keySize] using (show 160 + 33 ≤ 1064 by decide)) encodedAuth.2.2.1,
        record cap encodedAuth.2.2.2⟩, trivial⟩
  refine ⟨?_, ?_, ?_, pair.1, pair.2, ?_⟩
  · simpa only [decodedHeader, lowBase, BitVec.add_zero] using ivValue
  · simpa only [decodedHeader, lowBase] using nonceValue
  · simpa only [decodedHeader, lowBase, rawFlag, ready.flag.header] using flagWord
  · let bytes : ByteArray := ⟨(decodedHeader packet node iv nonce auth).associated.toArray⟩
    let v : ByteList := ⟨536, 24, bytes⟩
    have cap : bytes.size ≤ 512 := by
      change (iv.toList ++ (clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv))).toArray.size ≤ 512
      rw [List.size_toArray, List.length_append, Vector.length_toList, List.length_take, clear_bytes_length]
      omega
    have well : v.WellFormed := ⟨by change 24 ≤ 24; decide, by change 24 % 8 = 0; decide, by change 24 ≤ 536; decide, cap⟩
    have fit : 528 + v.size ≤ 1064 := by change 528 + 536 ≤ 1064; decide
    apply ready.encoded.preserved well (Nat.le_refl _) (extent := 536)
    · exact regionSlice_valid (headerRegion initial) 528 536 entry.headerPlaced fit
    · intro x h
      change (headerSlice initial 528 536).Contains x at h
      change some (none, final.mem.read x) = some (none, associated.mem.read x)
      rw [retained x (headerInside fit h)
        (fun q => regionSlices_disjoint _ 200 24 528 536 entry.headerPlaced (by simp) (by simp [headerRegion]) x ⟨q, h⟩)
        (fun q => regionSlices_disjoint _ 40 488 528 536 entry.headerPlaced (by simp) (by simp [headerRegion]) x ⟨q, h⟩)]

end Discv5.PacketDecode.X86_64
