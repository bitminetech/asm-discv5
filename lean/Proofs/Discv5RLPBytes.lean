import Reference.Discv5RLPBytes
import Proofs.Discv5RLPHeader

namespace Discv5.RLPBytes

theorem header_length (n : BitVec 64) :
    (header n).length = if n.toNat ≤ 55 then 1 else lengthBytes n + 1 :=
  Discv5.RLPHeader.reference_length n 0x80#64

theorem header_bound (n : BitVec 64) : (header n).length ≤ 9 :=
  Discv5.RLPHeader.reference_bound n 0x80#64

theorem reference_size (bytes : List (BitVec 8)) :
    bytes.length ≤ (reference bytes).length ∧ (reference bytes).length ≤ 9 + bytes.length := by
  cases bytes with
  | nil => decide
  | cons b rest =>
    cases rest with
    | nil =>
      have h := header_bound 1#64
      simp only [reference]
      split <;> simp_all
    | cons b' rest =>
      have h := header_bound (BitVec.ofNat 64 (b :: b' :: rest).length)
      simp only [reference, List.length_append]
      omega

end Discv5.RLPBytes
