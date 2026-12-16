import Proofs.Baseline

namespace Discv5.PacketEncode

/-- Word-level result at the end of the authentication-size checks.
    Only the handshake case is allowed to inspect the record count. -/
def authWord (flag count : BitVec 64) : Option (BitVec 64) :=
  if flag = 0#64 then some 32#64 else if flag = 1#64 then some 24#64
  else if flag = 2#64 ∧ count ≤ 300#64 then some (count + 131#64) else none

def wireTotal (flag header message : BitVec 64) :=
  if flag = 1#64 then header else header + (message + 16#64)

theorem auth_handshake (n : BitVec 64) :
    authWord 2#64 n = if 300#64 < n then none else some (n + 131#64) := by
  by_cases large : 300#64 < n
  · have h : ¬ n ≤ 300#64 := by simp only [BitVec.lt_def,BitVec.le_def] at *; omega
    simp [authWord,large,h]
  · have h : n ≤ 300#64 := by simp only [BitVec.lt_def,BitVec.le_def] at *; omega
    simp [authWord,large,h]

theorem auth_other {flag : BitVec 64} (notHandshake : flag ≠ 2#64) (n : BitVec 64) :
    authWord flag n =
      if flag = 0#64 then some 32#64 else if flag = 1#64 then some 24#64 else none := by
  simp [authWord,notHandshake]

end Discv5.PacketEncode
