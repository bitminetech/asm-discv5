import Models.Discv5ShellEndpointLinuxRISCV64Flow
import Proofs.Discv5ShellEndpointReference

namespace Discv5.ShellEndpoint.LinuxRISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.ENREndpoint (nativePort)

set_option linter.unusedSimpArgs false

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

private theorem mapped_slice (m : LinuxMapping) (p : Address) (whole start count : Nat)
    (fits : start + count ≤ whole) :
    mappedBytes m (p + BitVec.ofNat 64 start) count =
      (mappedBytes m p whole).extractLsb' (8 * start) (8 * count) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have byte : i / 8 < count := by omega
  have within : start + i / 8 < whole := by omega
  have bit : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have split : 8 * (i / 8) + i % 8 = i := by omega
  have high : 8 * (start + i / 8) + i % 8 = 8 * start + i := by omega
  have right := mapped_word_bit m p whole (start + i / 8) (i % 8) within bit
  have left := mapped_word_bit m (p + BitVec.ofNat 64 start) count (i / 8) (i % 8) byte bit
  rw [split, BitVec.add_assoc, ← BitVec.ofNat_add] at left
  rw [high] at right
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  exact left.trans right.symm

/-- Fixed-width reads of subfields of the same little-endian memory word. -/
theorem halves (m : LinuxMapping) (p : Address) :
    mappedBytes m p 2 = (mappedBytes m p 8).truncate 16 ∧
    mappedBytes m (p + 2#64) 2 = (mappedBytes m p 8).extractLsb' 16 16 ∧
    mappedBytes m (p + 4#64) 4 = (mappedBytes m p 8).extractLsb' 32 32 := by
  refine ⟨?_, mapped_slice m p 8 2 2 (by decide), mapped_slice m p 8 4 4 (by decide)⟩
  simpa using mapped_slice m p 8 0 2 (by decide)

theorem portSwap (m : LinuxMapping) (p : Address) :
    let w := (mappedBytes m (p + 2#64) 2).zeroExtend 64
    ((w >>> (8 : Nat)) &&& 255#64) ||| ((w &&& 255#64) <<< (8 : Nat)) =
      nativePort (udpPort (fields m p)) := by
  simp only [fields, mappedBytes, BitVec.add_assoc, show 2#64 + 1#64 = 3#64 from rfl]
  -- The UInt16 port has exactly the two input octets, high octet first.
  generalize m.byteAt (p + 2#64) = hi
  generalize m.byteAt (p + 3#64) = lo
  change _ = BitVec.ofNat 64 ((256 * hi.toNat + lo.toNat) % (2^16))
  have bound : 256 * hi.toNat + lo.toNat < 2^16 := by
    have := hi.isLt
    have := lo.isLt
    omega
  rw [Nat.mod_eq_of_lt bound]
  have port : BitVec.ofNat 64 (256 * hi.toNat + lo.toNat) = (hi ++ lo).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show 256 * hi.toNat + lo.toNat < 2^64 from by omega)]
    omega
  rw [port]
  apply BitVec.eq_of_getLsbD_eq
  intro i hiBound
  have mask (j : Nat) : (255#64).getLsbD j = decide (j < 8) := by
    change Nat.testBit (2^8 - 1) j = _
    exact Nat.testBit_two_pow_sub_one 8 j
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, mask]
  by_cases loBit : i < 8 <;> by_cases inWord : i < 16
  all_goals first | omega | skip
  all_goals
    have subFits : i - 8 < 64 := by omega
    have subOctet : i - 8 < 8 ↔ i < 16 := by omega
    have addFits : 8 + i < 64 ↔ i < 56 := by omega
    have addOut : ¬8 + i < 8 := by omega
    by_cases bound56 : i < 56
    all_goals first | omega | skip
    all_goals simp (discharger := omega) [loBit, inWord, hiBound, subFits, subOctet, addFits, addOut, bound56]


theorem zeroExtendBEq (a b : BitVec 16) :
    (a.zeroExtend 64 == b.zeroExtend 64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun h => ?_, congrArg (BitVec.zeroExtend 64)⟩
  apply BitVec.eq_of_toNat_eq
  have same := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64)] using same

theorem prefixOr (r : Sockaddr) :
    ((r.ipv6Low ||| (r.ipv6High.truncate 16).zeroExtend 64) == 0#64) = zeroPrefix r := by
  apply Bool.eq_iff_iff.mpr
  simp only [zeroPrefix, Bool.and_eq_true, beq_iff_eq, BitVec.or_eq_zero_iff]
  have eqZero : ((r.ipv6High.truncate 16).zeroExtend 64 = 0#64) ↔ r.ipv6High.truncate 16 = 0#16 := by
    have h := congrArg (fun b : Bool => b = true) (zeroExtendBEq (r.ipv6High.truncate 16) 0#16)
    simpa only [beq_iff_eq] using Iff.of_eq h
  rw [eqZero]

theorem mappedCheck (r : Sockaddr) :
    ipv4Mapped r = (zeroPrefix r && (r.ipv6High.extractLsb' 16 16 == 65535#16)) := by
  have split : r.ipv6High.truncate 32 =
      r.ipv6High.extractLsb' 16 16 ++ r.ipv6High.truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    have bit : i - 16 < 16 := by omega
    by_cases low : i < 16 <;> simp (discharger := omega) [inside, low, bit]
  have parts :
      r.ipv6High.truncate 32 = 0xffff0000#32 ↔
        r.ipv6High.truncate 16 = 0#16 ∧ r.ipv6High.extractLsb' 16 16 = 65535#16 := by
    rw [split, show 0xffff0000#32 = 65535#16 ++ 0#16 from rfl]
    constructor
    · intro h
      have lo := congrArg (BitVec.setWidth 16) h
      have hi := congrArg (fun v : BitVec 32 => v.extractLsb' 16 16) h
      exact ⟨by simpa only [BitVec.setWidth_append_eq_right] using lo,
        by simpa only [BitVec.extractLsb'_append_eq_left] using hi⟩
    · rintro ⟨lo, hi⟩
      rw [lo, hi]
  apply Bool.eq_iff_iff.mpr
  simp [ipv4Mapped, zeroPrefix, parts, and_assoc]

end Discv5.ShellEndpoint.LinuxRISCV64
