import EthLib.Base.Base64
import Reference.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode

/-- Decode the envelope to raw bytes. The ENR record parser is a separate
operation. Invalid input takes precedence over insufficient output space. -/
def ethLibReference (text : List (BitVec 8)) (recordSize : Nat) : Result :=
  match text with
  | e :: n :: r :: colon :: body =>
    if e = 101#8 ∧ n = 110#8 ∧ r = 114#8 ∧ colon = 58#8 then
      match EthLib.Base.Base64.decodeList 4 (body.map fun byte => Char.ofNat byte.toNat) with
      | .error _ => .invalidText
      | .ok bytes =>
        if 24 + bytes.length ≤ recordSize then
          .decoded (bytes.map UInt8.toBitVec)
        else
          .smallBuffer
    else .invalidText
  | _ => .invalidText

end Discv5.ENRTextDecode
