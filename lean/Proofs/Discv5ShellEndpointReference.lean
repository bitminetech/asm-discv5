import Reference.Discv5ShellEndpoint

namespace Discv5.ShellEndpoint

open Discv5.ENREndpoint (addressWord nativePort)

set_option linter.unusedSimpArgs false

private theorem octet (x : BitVec 8) :
    BitVec.ofNat 64 (UInt8.ofBitVec x).toNat = x.zeroExtend 64 := by
  change BitVec.ofNat 64 x.toNat = _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.mod_eq_of_lt (show x.toNat < 2^64 from by have := x.isLt; omega)]

private theorem subOctet (i n : Nat) : i - n < 8 ↔ i < n + 8 := by omega

private theorem ipv4Address (a : BitVec 32) (port : UInt16) :
    addressWord (ipv4Endpoint a port).ip.toArray 0 4 = a.zeroExtend 64 := by
  simp [addressWord, ipv4Endpoint, wordOctet, List.range_succ, octet, -UInt8.toNat_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases b0 : i < 8 <;> by_cases b1 : i < 16 <;> by_cases b2 : i < 24 <;> by_cases b3 : i < 32
  all_goals first | omega | skip
  all_goals
    have fits (n : Nat) : i - n < 64 := by omega
    simp (discharger := omega) [fits, subOctet, hi, b0, b1, b2, b3]

private theorem ipv6AddressLow (a b : BitVec 64) (port : UInt16) :
    addressWord (ipv6Endpoint a b port).ip.toArray 0 8 = a := by
  simp [addressWord, ipv6Endpoint, wordOctet, List.range_succ, octet, -UInt8.toNat_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases b0 : i < 8 <;> by_cases b1 : i < 16 <;> by_cases b2 : i < 24 <;> by_cases b3 : i < 32 <;>
    by_cases b4 : i < 40 <;> by_cases b5 : i < 48 <;> by_cases b6 : i < 56
  all_goals first | omega | skip
  all_goals
    have fits (n : Nat) : i - n < 64 := by omega
    simp (discharger := omega) [fits, subOctet, hi, b0, b1, b2, b3, b4, b5, b6]

private theorem ipv6AddressHigh (a b : BitVec 64) (port : UInt16) :
    addressWord (ipv6Endpoint a b port).ip.toArray 8 8 = b := by
  simp [addressWord, ipv6Endpoint, wordOctet, List.range_succ, octet, -UInt8.toNat_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases b0 : i < 8 <;> by_cases b1 : i < 16 <;> by_cases b2 : i < 24 <;> by_cases b3 : i < 32 <;>
    by_cases b4 : i < 40 <;> by_cases b5 : i < 48 <;> by_cases b6 : i < 56
  all_goals first | omega | skip
  all_goals
    have fits (n : Nat) : i - n < 64 := by omega
    simp (discharger := omega) [fits, subOctet, hi, b0, b1, b2, b3, b4, b5, b6]

theorem reference_words (s : Sockaddr) :
    reference s =
      if s.family = 2#16 then
        (1, ⟨nativePort (udpPort s), 4, s.ipv4.zeroExtend 64, 0⟩)
      else if s.family = 10#16 then
        if ipv4Mapped s then
          (1, ⟨nativePort (udpPort s), 4, ((s.ipv6High >>> (32 : Nat)).truncate 32).zeroExtend 64, 0⟩)
        else (1, ⟨nativePort (udpPort s), 6, s.ipv6Low, s.ipv6High⟩)
      else (0, ⟨nativePort (udpPort s), 0, 0, 0⟩) := by
  have port4 (a : BitVec 32) : (ipv4Endpoint a (udpPort s)).udp.getD 0 = udpPort s := rfl
  have port6 : (ipv6Endpoint s.ipv6Low s.ipv6High (udpPort s)).udp.getD 0 = udpPort s := rfl
  by_cases h4 : s.family = 2#16
  · simp [reference, decoded, h4, ipv4Address, port4]
  by_cases h6 : s.family = 10#16
  · by_cases hm : ipv4Mapped s
    · simp [reference, decoded, h4, h6, hm, ipv4Address, port4]
    · simp [reference, decoded, h4, h6, hm, ipv6AddressLow, ipv6AddressHigh, port6]
  simp [reference, decoded, h4, h6]

end Discv5.ShellEndpoint
