import ImportedProofs.Discv5Reply.Ref

namespace Discv5.Reply
open SendMessage MsgFinish
open Arm64 (Memory)
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_append)
open Discv5.Bucket.ARM64 (read64_bytes packed_wordBytes wordBytes)
open PacketEncode (Bytes)

theorem read_index (m : Memory) (a : Word) (n j : Nat) (fit : j < n) :
    (readBytes m a n)[j]'(by rwa [readBytes_length]) = m.read8 (a+BitVec.ofNat 64 j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [readBytes]
    | succ j =>
      simp only [readBytes,List.getElem_cons_succ]
      rw [ih _ _ (by omega),BitVec.add_assoc,show (1 : Word) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add,Nat.add_comm 1]

private theorem split (m : Memory) (a : Word) (n k : Nat) (xs : List (BitVec 8))
    (len : k < 2^64)
    (read : readBytes m a (8+n) = littleEndianWord k ++ xs) :
    m.read64 a = BitVec.ofNat 64 k ∧ readBytes m (a+8) n = xs := by
  rw [readBytes_append] at read
  obtain ⟨front,tail⟩ := List.append_inj read (readBytes_length _ _ 8)
  have word : wordBytes (BitVec.ofNat 64 k) = littleEndianWord k := by
    unfold wordBytes littleEndianWord
    rw [show List.range 8 = [0,1,2,3,4,5,6,7] from by decide]
    simp only [List.map_cons, List.map_nil, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt len, Nat.shiftRight_eq_div_pow]
  rw [read64_bytes,front,← word,packed_wordBytes]
  exact ⟨rfl,tail⟩

theorem descriptor {m : Memory} {a : Word} {n : Nat} {r : Request} {i : Input}
    (h : Assembled r i)
    (read : readBytes m a n = MsgFinish.reference r.kind r.payload) :
    Crypto.HMACSHA256.EncodedByteList m a ⟨1304,24,i.plaintext⟩ := by
  simp only [MsgFinish.reference,← h.bytes,native_size,List.append_assoc] at read
  have len := congrArg List.length read
  simp only [readBytes_length,List.length_append,native_size] at len
  change n = 8+(8+(8+i.plaintext.size)) at len
  rw [len] at read
  obtain ⟨cap,h1⟩ := split _ _ _ _ _ (by decide) read
  obtain ⟨off,h2⟩ := split _ _ _ _ _ (by decide) h1
  obtain ⟨cnt,h3⟩ := split _ _ _ _ _ (by have := h.size; omega) h2
  rw [BitVec.add_assoc] at cnt
  simp only [BitVec.add_assoc] at h3
  refine Bytes.encode ?_ cap off cnt
  change Bytes m (a+24) i.plaintext.data.toList
  intro j hj
  have fit : j < i.plaintext.size := by rw [Array.length_toList] at hj; exact hj
  have byte := read_index m (a+24) _ _ fit
  change readBytes m (a+24) _ = _ at h3
  simp only [h3,nativeBytes,List.getElem_map] at byte
  exact byte.symm

end Discv5.Reply
