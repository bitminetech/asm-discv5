import Proofs.Discv5ShellEndpointARM64Words
import Proofs.Discv5ShellEndpointReference

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint (Endpoint nativePort)
open Discv5.Bucket.ARM64 (read64_write64)

set_option maxRecDepth 7500
set_option maxHeartbeats 6500000

private def lane (m : Memory) (p : Address) (i : Nat) : Address :=
  m.read64 (p + BitVec.ofNat 64 i)

private def writeLane (m : Memory) (p : Address) (i : Nat) (w : Address) : Memory :=
  m.write64 (p + BitVec.ofNat 64 i) w

private def writeHalf (m : Memory) (p : Address) (i : Nat) (w : BitVec 32) : Memory :=
  m.write32 (p + BitVec.ofNat 64 i) w

private theorem read_lane (m : Memory) (p : Address) (i : Nat) (w : Address) :
    lane (writeLane m p i w) p i = w := read64_write64 m _ w

private theorem read_other (m : Memory) (p : Address) (w : Address) (i j : Nat)
    (a : i+8 ≤ 32) (b : j+8 ≤ 32) (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    lane (writeLane m p j w) p i = lane m p i :=
  read_other_word m p w a b apart

private theorem read_half_other (m : Memory) (p : Address) (w : BitVec 32) (i j : Nat)
    (a : i+8 ≤ 32) (b : j+4 ≤ 32) (apart : i+8 ≤ j ∨ j+4 ≤ i) :
    lane (writeHalf m p j w) p i = lane m p i :=
  read_other_half m p w a b apart

private theorem read_endpoint (m : Memory) (p : Address) :
    readEndpoint m p = ⟨lane m p 0, lane m p 8, lane m p 16, lane m p 24⟩ := by
  unfold readEndpoint lane
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]

theorem port_lanes (s : State) :
    lane (portStored s).mem (output s) 0 = port s ∧
    lane (portStored s).mem (output s) 8 = 0 ∧
    lane (portStored s).mem (output s) 16 = 0 ∧
    lane (portStored s).mem (output s) 24 = 0 := by
  let p := output s
  let first := writeLane s.mem p 0 0
  let second := writeLane first p 8 0
  let third := writeLane second p 16 0
  let fourth := writeLane third p 24 0
  let final := writeLane fourth p 0 (port s)
  change lane final p 0 = _ ∧ lane final p 8 = _ ∧ lane final p 16 = _ ∧ lane final p 24 = _
  refine ⟨read_lane fourth p 0 _, ?_, ?_, ?_⟩
  · dsimp only [final]
    rw [read_other fourth p _ 8 0 (by decide) (by decide) (by decide)]
    dsimp only [fourth]
    rw [read_other third p _ 8 24 (by decide) (by decide) (by decide)]
    dsimp only [third]
    rw [read_other second p _ 8 16 (by decide) (by decide) (by decide)]
    exact read_lane first p 8 _
  · dsimp only [final]
    rw [read_other fourth p _ 16 0 (by decide) (by decide) (by decide)]
    dsimp only [fourth]
    rw [read_other third p _ 16 24 (by decide) (by decide) (by decide)]
    exact read_lane second p 16 _
  · dsimp only [final]
    rw [read_other fourth p _ 24 0 (by decide) (by decide) (by decide)]
    exact read_lane third p 24 _

theorem ipv4_result (s u : State) (mem : u.mem = (portStored s).mem) (ip : BitVec 32)
    (value : (u.readReg64 (.gpr 11)).truncate 32 = ip) :
    readEndpoint (returned4 s u).mem (output s) = ⟨port s, 4, ip.zeroExtend 64, 0⟩ := by
  let p := output s
  let entry := (portStored s).mem
  let address := writeHalf entry p 16 ip
  let final := writeLane address p 8 4
  have eq : (returned4 s u).mem = final := by
    change (u.mem.write32 (output s + 16#64) ((u.readReg64 (.gpr 11)).truncate 32)).write64
      (output s + 8#64) 4 = _
    rw [mem, value]
    rfl
  rw [eq, read_endpoint]
  obtain ⟨portWord, _, zeroLow, zeroHigh⟩ := port_lanes s
  have portAfter := (read_other address p 4 0 8 (by decide) (by decide) (by decide)).trans
    ((read_half_other entry p ip 0 16 (by decide) (by decide) (by decide)).trans portWord)
  have lowBefore : entry.read64 (p + 16#64) = 0 := zeroLow
  have lowAfter : lane address p 16 = ip.zeroExtend 64 := read64_low entry (p + 16#64) ip lowBefore
  have addressAfter := (read_other address p 4 16 8 (by decide) (by decide) (by decide)).trans lowAfter
  have upperAfter := (read_other address p 4 24 8 (by decide) (by decide) (by decide)).trans
    ((read_half_other entry p ip 24 16 (by decide) (by decide) (by decide)).trans zeroHigh)
  rw [portAfter, read_lane address p 8 4, addressAfter, upperAfter]

theorem ipv6_result (s u : State) (mem : u.mem = (portStored s).mem) :
    readEndpoint (returned6 s u).mem (output s) =
      ⟨port s, 6, s.mem.read64 (input s + 8#64), s.mem.read64 (input s + 16#64)⟩ := by
  let p := output s
  let entry := (portStored s).mem
  let low := s.mem.read64 (input s + 8#64)
  let high := s.mem.read64 (input s + 16#64)
  let addressing := writeLane entry p 16 low
  let address := writeLane addressing p 24 high
  let final := writeLane address p 8 6
  have eq : (returned6 s u).mem = final := by
    change ((u.mem.write64 (output s + 16#64) low).write64 (output s + 24#64) high).write64 (output s + 8#64) 6 = _
    rw [mem]
    rfl
  rw [eq, read_endpoint]
  have portAfter := (read_other address p 6 0 8 (by decide) (by decide) (by decide)).trans
    ((read_other addressing p high 0 24 (by decide) (by decide) (by decide)).trans
      ((read_other entry p low 0 16 (by decide) (by decide) (by decide)).trans (port_lanes s).1))
  have lowAfter := (read_other address p 6 16 8 (by decide) (by decide) (by decide)).trans
    ((read_other addressing p high 16 24 (by decide) (by decide) (by decide)).trans (read_lane entry p 16 low))
  have highAfter := (read_other address p 6 24 8 (by decide) (by decide) (by decide)).trans
    (read_lane addressing p 24 high)
  rw [portAfter, read_lane address p 8 6, lowAfter, highAfter]

theorem rejected_result (s u : State) (mem : u.mem = (portStored s).mem) :
    readEndpoint (returned0 s u).mem (output s) = ⟨port s, 0, 0, 0⟩ := by
  change readEndpoint u.mem (output s) = _
  rw [mem, read_endpoint]
  obtain ⟨a,b,c,d⟩ := port_lanes s
  rw [a,b,c,d]


private theorem port_encoding (profile : Profile) (s : State) : nativePort (udpPort (fields profile s)) = port s := by
  unfold nativePort udpPort fields port
  dsimp only
  generalize s.mem.read8 (input s + 2#64) = hi
  generalize s.mem.read8 (input s + 3#64) = lo
  change BitVec.ofNat 64 ((256 * hi.toNat + lo.toNat) % (2^16)) = _
  have hiFit := hi.isLt
  have loFit := lo.isLt
  rw [Nat.mod_eq_of_lt (by omega : 256 * hi.toNat + lo.toNat < 2^16)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt loFit, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : 256 * hi.toNat + lo.toNat < 2^64)]
  omega

private theorem low32_halves (m : Memory) (a : Address) :
    m.read32 a = m.read16 (a + 2#64) ++ m.read16 a := by
  simp [Memory.read32, Memory.read16, BitVec.add_assoc]
  exact append_byte_assoc _ _ _

private theorem ipv6_mapped (profile : Profile) (s : State) :
    ipv4Mapped (fields profile s) = (lowPrefix s && mappedTag s) := by
  unfold ipv4Mapped fields lowPrefix mappedTag
  dsimp only
  rw [read64_halves s.mem (input s + 16#64), low32_halves s.mem (input s + 16#64)]
  simp only [BitVec.add_assoc, show 16#64 + 2#64 = 18#64 from rfl, show 16#64 + 4#64 = 20#64 from rfl]
  let low := s.mem.read64 (input s + 8#64)
  let high := s.mem.read32 (input s + 20#64)
  let first := s.mem.read16 (input s + 16#64)
  let second := s.mem.read16 (input s + 18#64)
  change (low == 0#64 && (high ++ (second ++ first)).extractLsb' 0 32 == 0xffff0000#32) =
    ((low ||| first.zeroExtend 64) == 0#64 && second == 65535#16)
  rw [BitVec.extractLsb'_append_eq_right]
  have blocks : second ++ first = 0xffff0000#32 ↔ first = 0#16 ∧ second = 65535#16 := by
    constructor
    · intro eq
      have a := congrArg (fun w : BitVec 32 => w.extractLsb' 0 16) eq
      have b := congrArg (fun w : BitVec 32 => w.extractLsb' 16 16) eq
      change (second ++ first).extractLsb' 0 16 = 0#16 at a
      change (second ++ first).extractLsb' 16 16 = 65535#16 at b
      rw [BitVec.extractLsb'_append_eq_right] at a
      rw [BitVec.extractLsb'_append_eq_left] at b
      exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      rw [a,b]
      rfl
  have firstZero : first.zeroExtend 64 = 0#64 ↔ first = 0#16 :=
    widening_preserves (target := 64) first (0#16) (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff, beq_iff_eq, BitVec.or_eq_zero_iff, blocks, firstZero, and_assoc]

private theorem mapped_address (profile : Profile) (s : State) :
    (((fields profile s).ipv6High >>> (32 : Nat)).truncate 32) = s.mem.read32 (input s + 20#64) := by
  unfold fields
  dsimp only
  rw [read64_halves, BitVec.add_assoc, show 16#64 + 4#64 = 20#64 from rfl]
  change (((s.mem.read32 (input s + 20#64) ++ s.mem.read32 (input s + 16#64)) >>> (32 : Nat)).setWidth 32) = _
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.extractLsb'_append_eq_left]

private theorem ipv6_tag (profile : Profile) : (inet6 profile).zeroExtend 16 ≠ 2#16 := by cases profile <;> decide

private theorem widened_low32 (value : BitVec 32) : (value.zeroExtend 64).truncate 32 = value := by
  simp [BitVec.truncate, BitVec.zeroExtend]

theorem state_result (profile : Profile) (s : State) : Result profile s (nativeState profile s) := by
  unfold Result
  dsimp only
  rw [reference_words, port_encoding, ipv6_mapped, mapped_address]
  by_cases four : is4 profile s
  · have native : family profile s = 2#16 := four
    have tag : (fields profile s).family = 2#16 := by
      change familyTag profile s = _
      simp [familyTag, native]
    rw [nativeState, if_pos four, if_pos tag]
    exact ⟨rfl, ipv4_result s (ready4 profile s) rfl _ (widened_low32 (s.mem.read32 (input s + 4#64)))⟩
  · have native : family profile s ≠ 2#16 := four
    by_cases six : is6 profile s
    · have sixNative : family profile s = (inet6 profile).zeroExtend 16 := six
      have tag : (fields profile s).family = 10#16 := by
        change familyTag profile s = _
        simp [familyTag, sixNative, ipv6_tag]
      rw [nativeState, if_neg four, if_pos six, if_neg (by rw [tag]; decide : (fields profile s).family ≠ 2#16),
        if_pos tag]
      cases lowPrefix s && mappedTag s
      · simp only [Bool.false_eq_true, if_false]
        have mem : (ready6 profile s).mem = (portStored s).mem := by
          unfold ready6
          split <;> rfl
        exact ⟨rfl, ipv6_result s (ready6 profile s) mem⟩
      · exact ⟨rfl, ipv4_result s (readyMapped profile s) rfl _
          (widened_low32 (s.mem.read32 (input s + 20#64)))⟩
    · have sixNative : family profile s ≠ (inet6 profile).zeroExtend 16 := six
      have tag : (fields profile s).family = 0#16 := by
        change familyTag profile s = _
        simp [familyTag, native, sixNative]
      rw [nativeState, if_neg four, if_neg six, if_neg (by rw [tag]; decide : (fields profile s).family ≠ 2#16),
        if_neg (by rw [tag]; decide : (fields profile s).family ≠ 10#16)]
      exact ⟨rfl, rejected_result s (afterFamily6 profile s 32) rfl⟩

end Discv5.ShellEndpoint.ARM64
