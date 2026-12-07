import Proofs.Discv5ShellSockaddrRISCV64LinuxOutput

namespace Discv5.ShellSockaddr.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem octet_cases {i : Nat} (bound : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega

local macro "split_octet " i:ident " using " h:ident : tactic =>
  `(tactic| rcases octet_cases $h with
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst $i)

private theorem packedByte (m : LinuxMapping) (p : Address) (w i : Nat) (inside : i < w) :
    (mappedBytes m p w).extractLsb' (8 * i) 8 = m.byteAt (p + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  exact mapped_word_bit m p w i bit inside hb

private theorem ipv4Octet {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 4}
    {port : UInt16} (inputLayout : Encoded place s (.ipv4 e port)) (i : Fin 4) :
    (fields place.mapping (source s)).ipv4.extractLsb' (8 * i.val) 8 = e.ip[i].toBitVec := by
  change (mappedBytes place.mapping (source s + 16#64) 4).extractLsb' (8 * i.val) 8 = _
  rw [packedByte _ _ _ _ i.isLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inputLayout.2.2.2 i

private theorem ipv6LowOctet {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 16}
    {port : UInt16} (inputLayout : Encoded place s (.ipv6 e port)) (i : Fin 8) :
    (fields place.mapping (source s)).ipv6Low.extractLsb' (8 * i.val) 8 =
      e.ip[(⟨i.val, by have := i.isLt; omega⟩ : Fin 16)].toBitVec := by
  change (mappedBytes place.mapping (source s + 16#64) 8).extractLsb' (8 * i.val) 8 = _
  rw [packedByte _ _ _ _ i.isLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inputLayout.2.2.2 ⟨i.val, by have := i.isLt; omega⟩

private theorem ipv6HighOctet {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 16}
    {port : UInt16} (inputLayout : Encoded place s (.ipv6 e port)) (i : Fin 8) :
    (fields place.mapping (source s)).ipv6High.extractLsb' (8 * i.val) 8 =
      e.ip[(⟨8 + i.val, by have := i.isLt; omega⟩ : Fin 16)].toBitVec := by
  change (mappedBytes place.mapping (source s + 24#64) 8).extractLsb' (8 * i.val) 8 = _
  rw [packedByte _ _ _ _ i.isLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [← Nat.add_assoc] using inputLayout.2.2.2 ⟨8 + i.val, by have := i.isLt; omega⟩

private theorem portOctets (p : UInt16) (word : Address) (exactWord : word.truncate 16 = p.toBitVec) :
    swappedPort word = p.toBitVec.extractLsb' 0 8 ++ p.toBitVec.extractLsb' 8 8 := by
  rw [← exactWord]
  simp only [swappedPort, BitVec.truncate,
    BitVec.extractLsb'_setWidth_of_le (by decide : 0 + 8 ≤ 16),
    BitVec.extractLsb'_setWidth_of_le (by decide : 8 + 8 ≤ 16)]

private theorem rejectedBytes (i : Nat) (inside : i < 32) (old : BitVec 8) :
    zeroPlan.foldl (Write.byte i) old = 0#8 := by
  split_octet i using inside <;> simp [zeroPlan, Write.byte]

private theorem v4Bytes {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 4}
    {p : UInt16} (inputLayout : Encoded place s (.ipv4 e p)) (i : Nat) (inside : i < 32) (old : BitVec 8) :
    (writePlan 4#64 (fields place.mapping (source s))).foldl (Write.byte i) old =
      ((encoded .linux false e.ip p 4 false).byte i).toBitVec := by
  let f := fields place.mapping (source s)
  have tag : f.family = 4#64 := inputLayout.2.1
  have port := portOctets p f.port inputLayout.2.2.1
  have ip (j : Fin 4) := ipv4Octet inputLayout j
  have cleared := rejectedBytes i inside old
  simp only [writePlan, List.foldl_append, cleared]
  split_octet i using inside <;>
    simp [Write.byte, tag, port, f, encoded, header, networkPort,
      BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.extractLsb'_append_eq_ite,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left, BitVec.setWidth_append_eq_right,
      ip 0, ip 1, ip 2, ip 3]
  all_goals first | exact ip 0 | exact ip 1 | exact ip 2 | exact ip 3 | exact BitVec.setWidth_append_eq_right | exact BitVec.extractLsb'_append_eq_left

private theorem mappedBytes4 {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 4}
    {p : UInt16} (inputLayout : Encoded place s (.ipv4 e p)) (i : Nat) (inside : i < 32) (old : BitVec 8) :
    (writePlan 6#64 (fields place.mapping (source s))).foldl (Write.byte i) old =
      ((encoded .linux true e.ip p 20 true).byte i).toBitVec := by
  let f := fields place.mapping (source s)
  have tag : f.family = 4#64 := inputLayout.2.1
  have port := portOctets p f.port inputLayout.2.2.1
  have ip (j : Fin 4) := ipv4Octet inputLayout j
  have cleared := rejectedBytes i inside old
  simp only [writePlan, List.foldl_append, cleared]
  split_octet i using inside <;>
    simp [Write.byte, tag, port, f, encoded, header, networkPort,
      BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.extractLsb'_append_eq_ite,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left, BitVec.setWidth_append_eq_right,
      ip 0, ip 1, ip 2, ip 3]
  all_goals first | exact ip 0 | exact ip 1 | exact ip 2 | exact ip 3 | exact BitVec.setWidth_append_eq_right | exact BitVec.extractLsb'_append_eq_left

private theorem v6Bytes {place : Placement} {s : Machine} {e : EthLib.Networking.Enr.Endpoint 16}
    {p : UInt16} (inputLayout : Encoded place s (.ipv6 e p)) (i : Nat) (inside : i < 32) (old : BitVec 8) :
    (writePlan 6#64 (fields place.mapping (source s))).foldl (Write.byte i) old =
      ((encoded .linux true e.ip p 8 false).byte i).toBitVec := by
  let f := fields place.mapping (source s)
  have tag : f.family = 6#64 := inputLayout.2.1
  have port := portOctets p f.port inputLayout.2.2.1
  have cleared := rejectedBytes i inside old
  have changes : writePlan 6#64 f =
      zeroPlan ++ [⟨0,2,10⟩, ⟨2,2,swappedPort f.port⟩, ⟨8,8,f.ipv6Low⟩, ⟨16,8,f.ipv6High⟩] := by
    simp [writePlan, tag]
  change (writePlan 6#64 f).foldl (Write.byte i) old = _
  rw [changes, List.foldl_append, cleared]
  by_cases headerBytes : i < 4
  · have one : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases one with rfl | rfl | rfl | rfl <;>
      simp [Write.byte, port, encoded, header, networkPort, BitVec.setWidth_ushiftRight_eq_extractLsb]
    all_goals first | exact BitVec.setWidth_append_eq_right | exact BitVec.extractLsb'_append_eq_left
  have noHead : ¬i < 2 := by omega
  by_cases beforeIP : i < 8
  · have past16 : ¬16 ≤ i := by omega
    exact by simp [Write.byte, encoded, noHead, headerBytes, beforeIP, (show ¬8 ≤ i by omega), past16]
  have from8 : 8 ≤ i := by omega
  by_cases inLow : i < 16
  · have past16 : ¬16 ≤ i := by omega
    have inIP : i < 24 := by omega
    have index : i - 8 < 16 := by omega
    have fact := ipv6LowOctet inputLayout ⟨i-8, by omega⟩
    simpa [Write.byte, encoded, noHead, headerBytes, from8, inLow, past16, inIP, index,
      BitVec.setWidth_ushiftRight_eq_extractLsb, f] using fact
  have from16 : 16 ≤ i := by omega
  by_cases inHigh : i < 24
  · have index : i - 8 < 16 := by omega
    have same : 8 + (i - 16) = i - 8 := by omega
    have fact := ipv6HighOctet inputLayout ⟨i-16, by omega⟩
    simpa [Write.byte, encoded, noHead, headerBytes, from8, from16, inLow, inHigh, index, same,
      BitVec.setWidth_ushiftRight_eq_extractLsb, f] using fact
  · simp [Write.byte, encoded, noHead, headerBytes, from8, from16, inLow, inHigh]

private theorem familyEq (value tag : Address) :
    UInt64.ofNat value.toNat = UInt64.ofNat tag.toNat ↔ value = tag := by
  constructor
  · intro eq
    apply BitVec.eq_of_toNat_eq
    have h := congrArg UInt64.toNat eq
    simpa [Nat.mod_eq_of_lt value.isLt, Nat.mod_eq_of_lt tag.isLt] using h
  · exact congrArg (fun v : Address => UInt64.ofNat v.toNat)

theorem typed_reference {place : Placement} {s t : Machine} {e : UDPEndpoint} (entry : Entry place s)
    (run : VerifiedRun place s t) (encodedInput : Encoded place s e) : Encodes place s t e := by
  have cmp4 : (UInt64.ofBitVec (socketFamily s) = 4) ↔ socketFamily s = 4#64 := by
    simpa using familyEq (socketFamily s) 4#64
  have cmp6 : (UInt64.ofBitVec (socketFamily s) = 6) ↔ socketFamily s = 6#64 := by
    simpa using familyEq (socketFamily s) 6#64
  have output (i : Nat) (inside : i < 32) := nativeOutputByte entry run i inside
  have value := run.value
  cases e with
  | ipv4 e p =>
    have tag : (fields place.mapping (source s)).family = 4#64 := encodedInput.2.1
    by_cases family4 : socketFamily s = 4#64
    · refine ⟨?_, ?_⟩
      · simpa [sockaddr, cmp4, family4, encoded, resultLength, tag] using value
      · intro i inside
        rw [output i inside]
        simpa [sockaddr, cmp4, family4] using v4Bytes encodedInput i inside _
    by_cases family6 : socketFamily s = 6#64
    · refine ⟨?_, ?_⟩
      · simpa [sockaddr, cmp4, cmp6, family4, family6, encoded, resultLength, tag] using value
      · intro i inside
        rw [output i inside]
        simpa [sockaddr, cmp4, cmp6, family4, family6] using mappedBytes4 encodedInput i inside _
    · refine ⟨?_, ?_⟩
      · simpa [sockaddr, cmp4, cmp6, family4, family6, resultLength, tag] using value
      · intro i inside
        rw [output i inside]
        simpa [sockaddr, cmp4, cmp6, family4, family6, writePlan] using rejectedBytes i inside _
  | ipv6 e p =>
    have tag : (fields place.mapping (source s)).family = 6#64 := encodedInput.2.1
    by_cases family6 : socketFamily s = 6#64
    · refine ⟨?_, ?_⟩
      · simpa [sockaddr, cmp6, family6, encoded, resultLength, tag] using value
      · intro i inside
        rw [output i inside]
        simpa [sockaddr, cmp6, family6] using v6Bytes encodedInput i inside _
    · refine ⟨?_, ?_⟩
      · simpa [sockaddr, cmp6, family6, resultLength, tag] using value
      · intro i inside
        rw [output i inside]
        by_cases family4 : socketFamily s = 4#64 <;>
          simpa [sockaddr, cmp6, family6, family4, tag, writePlan] using rejectedBytes i inside _

theorem malformed_reference {place : Placement} {s t : Machine} (entry : Entry place s)
    (run : VerifiedRun place s t)
    (tag4 : (fields place.mapping (source s)).family ≠ 4#64)
    (tag6 : (fields place.mapping (source s)).family ≠ 6#64) :
    t.regs.get? .x10 = some 0#64 ∧
    ∀ i < 32, (outputView place t).byteAt (destination s + BitVec.ofNat 64 i) =
      (rejectedLayout (socketFamily s) (fields place.mapping (source s)).port i).toBitVec := by
  refine ⟨by simpa [resultLength, tag4, tag6] using run.value, ?_⟩
  intro i inside
  rw [nativeOutputByte entry run i inside]
  let f := fields place.mapping (source s)
  have swap := portOctets (UInt16.ofBitVec (f.port.truncate 16)) f.port rfl
  by_cases s6 : socketFamily s = 6#64
  · split_octet i using inside <;>
      simp [rejectedLayout, s6, tag4, tag6, f, writePlan, zeroPlan, Write.byte, header, networkPort,
        swap, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.setWidth_append_eq_right]
    all_goals first | exact BitVec.setWidth_append_eq_right | exact BitVec.extractLsb'_append_eq_left
  · by_cases s4 : socketFamily s = 4#64 <;>
      simpa [rejectedLayout, s4, s6, tag4, writePlan] using rejectedBytes i inside
        ((outputView place s).byteAt (destination s + BitVec.ofNat 64 i))

end Discv5.ShellSockaddr.RISCV64.Linux
