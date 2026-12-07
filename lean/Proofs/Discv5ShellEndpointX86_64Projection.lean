import Proofs.Discv5ShellEndpointX86_64Mapped

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (readN_bit)

set_option linter.unusedSimpArgs false

theorem read_slice_bits (m : Mem) (p : Address) (total off width : Nat)
    (fits : off+width ≤ total) (narrow : total ≤ 8) :
    (m.readN p total).extractLsb' (8*off) (8*width) =
      (m.readN (p+BitVec.ofNat 64 off) width).truncate (8*width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  unfold BitVec.truncate
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, fit, decide_true, Bool.true_and]
  let byte := i / 8
  let bit := i % 8
  have eq : 8*byte+bit = i := by dsimp [byte, bit]; omega
  have inByte : bit < 8 := by dsimp [bit]; omega
  have byteFits : byte < width := by dsimp [byte]; omega
  have u := readN_bit m p total (off+byte) bit (by omega) inByte (by omega)
  have v := readN_bit m (p+BitVec.ofNat 64 off) width byte bit byteFits inByte (by omega)
  have group : 8*(off+byte)+bit = 8*off+i := by omega
  rw [group] at u
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add] at v
  exact u.trans v.symm

theorem family4_iff (profile : Profile) (s : Cpu) : familyTag profile s = 2#16 ↔ family profile s = 2#64 := by
  unfold familyTag
  by_cases a : family profile s = 2 <;> by_cases b : family profile s = inet6 profile <;> simp [a,b]

theorem family6_iff (profile : Profile) (s : Cpu) : familyTag profile s = 10#16 ↔ family profile s = inet6 profile := by
  have distinct : inet6 profile ≠ 2#64 := by cases profile <;> decide
  unfold familyTag
  by_cases a : family profile s = 2#64
  · simp [a, distinct, Ne.symm distinct]
  · by_cases b : family profile s = inet6 profile <;> simp [a,b,distinct]

theorem low_or_eq (x y : Address) : x ||| y = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    have zero (i : Nat) : x.getLsbD i = false ∧ y.getLsbD i = false := by
      have e := congrArg (fun w : Address => w.getLsbD i) h
      simpa only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] using e
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i _
      simpa only [BitVec.getLsbD_zero] using (zero i).1
    · apply BitVec.eq_of_getLsbD_eq
      intro i _
      simpa only [BitVec.getLsbD_zero] using (zero i).2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem from_half {v : Address} (n : Value.trunc .w v = v) (a : BitVec 16) :
    v.truncate 16 = a ↔ v = a.zeroExtend 64 := by
  constructor
  · intro e
    have h := congrArg (BitVec.zeroExtend 64) e
    rwa [← low16, n] at h
  · rintro rfl
    simp [BitVec.truncate, BitVec.zeroExtend]

theorem mapped_iff (profile : Profile) (s : Cpu) :
    ipv4Mapped (fields profile s) = (lowPrefix s && mappedTag s) := by
  let p := input s + 16#64
  let w := s.mem.readSize .q p
  let lo := s.mem.readSize .w p
  let hi := s.mem.readSize .w (input s+18#64)
  have lower : w.extractLsb' 0 16 = lo.truncate 16 := by
    have a := read_slice_bits s.mem p 8 0 2 (by decide) (by decide)
    simpa only [BitVec.add_zero] using a
  have upper : w.extractLsb' 16 16 = hi.truncate 16 := by
    have a := read_slice_bits s.mem p 8 2 2 (by decide) (by decide)
    have addr : p + BitVec.ofNat 64 2 = input s+18#64 := by
      unfold p
      rw [BitVec.add_assoc]
      rfl
    rwa [addr] at a
  have blocks : w.truncate 32 = hi.truncate 16 ++ lo.truncate 16 := by
    rw [← upper, ← lower, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 0+16)]
    rfl
  change ((s.mem.readSize .q (input s+8#64) == 0#64) && (w.truncate 32 == 0xffff0000#32)) =
    (((s.mem.readSize .q (input s+8#64) ||| lo) == 0#64) && (hi == 65535#64))
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff, beq_iff_eq, low_or_eq, blocks]
  have compare : hi.truncate 16 ++ lo.truncate 16 = 0xffff0000#32 ↔ lo = 0#64 ∧ hi = 65535#64 := by
    constructor
    · intro same
      have a := congrArg (fun x : BitVec 32 => x.extractLsb' 0 16) same
      have b := congrArg (fun x : BitVec 32 => x.extractLsb' 16 16) same
      change (hi.truncate 16 ++ lo.truncate 16).extractLsb' 0 16 = 0#16 at a
      rw [BitVec.extractLsb'_append_eq_right] at a
      change (hi.truncate 16 ++ lo.truncate 16).extractLsb' 16 16 = 65535#16 at b
      rw [BitVec.extractLsb'_append_eq_left] at b
      exact ⟨(from_half (narrow_read _ _ .w .w (by decide)) 0).mp a,
        (from_half (narrow_read _ _ .w .w (by decide)) 65535).mp b⟩
    · rintro ⟨a,b⟩
      rw [a,b]
      rfl
  rw [compare, and_assoc]

theorem mapped_word (profile : Profile) (s : Cpu) :
    (((fields profile s).ipv6High >>> (32 : Nat)).truncate 32).zeroExtend 64 =
      s.mem.readSize .d (input s+20#64) := by
  have a := read_slice_bits s.mem (input s+16#64) 8 4 4 (by decide) (by decide)
  have addr : input s+16#64 + BitVec.ofNat 64 4 = input s+20#64 := by rw [BitVec.add_assoc]; rfl
  rw [addr] at a
  change (s.mem.readSize .q (input s+16#64)).extractLsb' 32 32 =
    (s.mem.readSize .d (input s+20#64)).truncate 32 at a
  change ((s.mem.readSize .q (input s+16#64) >>> (32 : Nat)).setWidth 32).zeroExtend 64 = _
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb, a, ← Discv5.IPLAN.X86_64.low32]
  exact narrow_read _ _ .d .d (by decide)

end Discv5.ShellEndpoint.X86_64
