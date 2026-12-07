import Reference.Discv5ENRTextEthLib
import EthLib.Networking.Enr.Record

namespace Discv5.ENRTextDecode

open EthLib.Networking.Enr

/-- The bytes returned by the envelope reference are exactly the bytes that
EthLib's text decoder hands to its ENR record parser. -/
theorem decoded_input_to_record {text bytes : List (BitVec 8)} {capacity : Nat}
    (decoded : ethLibReference text capacity = .decoded bytes) :
    ∃ raw : List UInt8, bytes = raw.map UInt8.toBitVec ∧
      fromText (String.ofList (text.map fun byte => Char.ofNat byte.toNat)) = decode ⟨raw.toArray⟩ := by
  rcases text with _ | ⟨e, _ | ⟨n, _ | ⟨r, _ | ⟨colon, body⟩⟩⟩⟩
  all_goals try contradiction
  by_cases hasPrefix : e = 101#8 ∧ n = 110#8 ∧ r = 114#8 ∧ colon = 58#8
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hasPrefix
    cases rawResult : EthLib.Base.Base64.decodeList 4 (body.map fun byte => Char.ofNat byte.toNat) with
    | error error => simp [ethLibReference, rawResult] at decoded
    | ok raw =>
      have sameBytes : bytes = raw.map UInt8.toBitVec := by
        by_cases enough : 24 + raw.length ≤ capacity
        · simpa [ethLibReference, rawResult, enough] using decoded.symm
        · simp [ethLibReference, rawResult, enough] at decoded
      refine ⟨raw, sameBytes, ?_⟩
      simp only [List.map_cons, String.toList_ofList, fromText, TEXT_PREFIX, List.length_cons, List.length_nil]
      change ((EthLib.Base.Base64.decodeList 4 (body.map fun byte => Char.ofNat byte.toNat)).mapError .base64 >>= fun raw =>
          decode ⟨raw.toArray⟩) = decode ⟨raw.toArray⟩
      rw [rawResult]
      rfl
  · simp [ethLibReference, hasPrefix] at decoded

end Discv5.ENRTextDecode
