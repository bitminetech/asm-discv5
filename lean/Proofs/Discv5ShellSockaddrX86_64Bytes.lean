import Proofs.Discv5ShellSockaddrX86_64Paths

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (readN_bit writeN_outside read_written_byte)

set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem read_word_byte (m : Mem) (base : Address) (n i : Nat) (inside : i < n) (width : n ≤ 8) :
    (m.readN base n).extractLsb' (8*i) 8 = m.read (base + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  simp only [BitVec.getLsbD_extractLsb', bound, decide_true, Bool.true_and]
  exact readN_bit m base n i j inside bound (by omega)

theorem written_byte (m : Mem) (base value : Address) (size : Size) (off i : Nat)
    (extent : i < 32) (fit : off + size.bytes ≤ 32) :
    (m.writeSize size (base + BitVec.ofNat 64 off) value).read (base + BitVec.ofNat 64 i) =
      if off ≤ i ∧ i < off + size.bytes then value.extractLsb' (8*(i-off)) 8
      else m.read (base + BitVec.ofNat 64 i) := by
  have width : size.bytes ≤ 8 := by cases size <;> decide
  by_cases inside : off ≤ i ∧ i < off + size.bytes
  · rw [if_pos inside]
    have h : i = off + (i-off) := by omega
    have address : base + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 (i-off) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← h]
    unfold Mem.writeSize
    conv => lhs; rw [address]
    rw [read_written_byte _ _ _ _ _ (by omega) width, BitVec.setWidth_ushiftRight_eq_extractLsb]
  · rw [if_neg inside, Mem.writeSize]
    apply writeN_outside
    intro j hj eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show off+j < 2^64 by omega)] at same
    exact inside ⟨by omega, by omega⟩

theorem cleared_byte (s : Cpu) (i : Nat) (bound : i < 32) :
    (clearedMemory s).read (output s + BitVec.ofNat 64 i) = 0 := by
  change ((((s.mem.writeSize .q (output s + BitVec.ofNat 64 0) 0).writeSize .q
    (output s + BitVec.ofNat 64 8) 0).writeSize .q (output s + BitVec.ofNat 64 16) 0).writeSize .q
    (output s + BitVec.ofNat 64 24) 0).read _ = _
  rw [written_byte _ _ _ _ _ _ bound (by decide)]
  split
  · exact BitVec.extractLsb'_zero
  · rw [written_byte _ _ _ _ _ _ bound (by decide)]
    split
    · exact BitVec.extractLsb'_zero
    · rw [written_byte _ _ _ _ _ _ bound (by decide)]
      split
      · exact BitVec.extractLsb'_zero
      · rw [written_byte _ _ _ _ _ _ bound (by decide), if_pos]
        · exact BitVec.extractLsb'_zero
        · simp only [Size.bytes] at *
          omega

theorem port_low (s : Cpu) (p : UInt16)
    (related : s.mem.readSize .q (input s) = p.toBitVec.zeroExtend 64)
    (j : Nat) (small : j < 16) :
    (portWord s).getLsbD j = p.toBitVec.getLsbD j := by
  let byte := j / 8
  let bit := j % 8
  have eq : 8*byte+bit = j := by dsimp [byte, bit]; omega
  have fits : byte < 2 := by dsimp [byte]; omega
  have inByte : bit < 8 := by dsimp [bit]; omega
  have inWord : 8*byte+bit < 64 := by omega
  have w := readN_bit s.mem (input s) 2 byte bit fits inByte inWord
  have q := readN_bit s.mem (input s) 8 byte bit (by omega) inByte inWord
  have same : (portWord s).getLsbD (8*byte+bit) = (s.mem.readSize .q (input s)).getLsbD (8*byte+bit) :=
    w.trans q.symm
  rw [eq, related] at same
  simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show j < 64 by omega] using same

theorem network_octet (s : Cpu) (p : UInt16)
    (related : s.mem.readSize .q (input s) = p.toBitVec.zeroExtend 64)
    (i : Nat) (bound : i < 2) :
    (reversedPort s).extractLsb' (8*i) 8 = (networkPort p i).toBitVec := by
  have view : reversedPort s = Value.trunc .w (Value.writeView .w (portLoaded s).regs.r9
      (Flags.rotResult .rol .w (Value.trunc .w (Value.writeView .d s.regs.r9 (Value.zext .w (portWord s)))) false 8)) := by
    rfl
  rw [view]
  apply BitVec.eq_of_getLsbD_eq
  intro j small
  simp only [networkPort, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', small,
    decide_true, Bool.true_and]
  have inputBit (k : Nat) (fit : k < 16) :
      (Value.trunc .w (Value.writeView .d s.regs.r9 (Value.zext .w (portWord s)))).getLsbD k =
        p.toBitVec.getLsbD k := by
    simp only [Value.trunc_getLsbD, Value.writeView, Value.zext, Size.bits]
    simp [fit, show k < 32 by omega, port_low s p related k fit]
  have which : i = 0 ∨ i = 1 := by omega
  rcases which with rfl | rfl
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceSub, Nat.reduceMul]
    rw [Value.trunc_getLsbD_low _ _ _ (by change j < 16; omega), Value.writeView_getLsbD_w, if_pos (by omega)]
    simp only [Flags.rotResult, Size.bits, Nat.reduceSub, Value.trunc_getLsbD, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    simp only [show ¬j ≥ 8 by omega, show j < 16 by omega, show j < 64 by omega, small,
      decide_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
    have h := inputBit (8+j) (by omega)
    rw [Value.trunc_getLsbD] at h
    simpa [small] using h
  · simp only [Nat.mul_one, Nat.reduceSub, Nat.mul_zero, Nat.zero_add]
    rw [Value.trunc_getLsbD_low _ _ _ (by change 8+j < 16; omega), Value.writeView_getLsbD_w, if_pos (by omega)]
    simp only [Flags.rotResult, Size.bits, Nat.reduceSub, Value.trunc_getLsbD, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have no : ¬ 8+(8+j) < 16 := by omega
    have h := inputBit j (by omega)
    rw [Value.trunc_getLsbD] at h
    simp [show 8+j < 16 by omega, show 8+j < 64 by omega, no, show ¬8+j < 8 by omega,
      show 8+j-8 = j by omega, small, h]
    exact h

private theorem octet_cases {i : Nat} (bound : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega

local macro "split_socket_octet " i:ident " using " h:ident : tactic =>
  `(tactic| rcases octet_cases $h with
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst $i)

theorem read32_byte (m : Mem) (p : Address) (i : Nat) (fits : i < 4) :
    (Value.trunc .d (m.readSize .d (p + 16#64))).extractLsb' (8*i) 8 =
      m.read (p + BitVec.ofNat 64 (16+i)) := by
  have h : (m.readSize .d (p + 16#64)).extractLsb' (8*i) 8 =
      m.read (p + BitVec.ofNat 64 (16+i)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact read_word_byte _ _ 4 _ fits (by decide)
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  simp only [BitVec.getLsbD_extractLsb', bound, decide_true, Bool.true_and,
    Value.trunc_getLsbD_low .d _ _ (by change 8*i+j < 32; omega)]

theorem read64_byte (m : Mem) (p : Address) (loc i : Nat) (fits : i < 8) :
    (m.readSize .q (p + BitVec.ofNat 64 loc)).extractLsb' (8*i) 8 =
      m.read (p + BitVec.ofNat 64 (loc+i)) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact read_word_byte _ _ 8 _ fits (by decide)

theorem ipv4_bytes (profile : Profile) (s : Cpu) (e : EthLib.Networking.Enr.Endpoint 4) (p : UInt16)
    (layout : Encoded s (.ipv4 e p)) (i : Nat) (bound : i < 32) :
    (v4Memory profile s).read (output s + BitVec.ofNat 64 i) =
      ((encoded (profileABI profile) false e.ip p 4 false).byte i).toBitVec := by
  obtain ⟨_, _, port, ip, _⟩ := layout
  have lo := network_octet s p port 0 (by decide)
  have hi := network_octet s p port 1 (by decide)
  have oct0 := (read32_byte s.mem (input s) 0 (by decide)).trans (ip 0)
  have oct1 := (read32_byte s.mem (input s) 1 (by decide)).trans (ip 1)
  have oct2 := (read32_byte s.mem (input s) 2 (by decide)).trans (ip 2)
  have oct3 := (read32_byte s.mem (input s) 3 (by decide)).trans (ip 3)
  split_socket_octet i using bound <;> cases profile <;>
    simp (disch := decide) only [v4Memory, headerMemory, familyWord, if_pos, if_neg,
      reduceCtorEq, written_byte, cleared_byte, lo, hi, oct0, oct1, oct2, oct3,
      Nat.reduceAdd, Nat.reduceSub, false_and, true_and]
    <;> simp [encoded, profileABI, Discv5.ShellSockaddr.header, Vector.getElem_toArray, getElem!_pos] <;> rfl

theorem mapped_bytes (profile : Profile) (s : Cpu) (e : EthLib.Networking.Enr.Endpoint 4) (p : UInt16)
    (layout : Encoded s (.ipv4 e p)) (i : Nat) (bound : i < 32) :
    (v6Memory profile s).read (output s + BitVec.ofNat 64 i) =
      ((encoded (profileABI profile) true e.ip p 20 true).byte i).toBitVec := by
  obtain ⟨_, tag4, port, ip, _⟩ := layout
  have lo := network_octet s p port 0 (by decide)
  have hi := network_octet s p port 1 (by decide)
  have oct0 := (read32_byte s.mem (input s) 0 (by decide)).trans (ip 0)
  have oct1 := (read32_byte s.mem (input s) 1 (by decide)).trans (ip 1)
  have oct2 := (read32_byte s.mem (input s) 2 (by decide)).trans (ip 2)
  have oct3 := (read32_byte s.mem (input s) 3 (by decide)).trans (ip 3)
  split_socket_octet i using bound <;> cases profile <;>
    simp (disch := decide) only [v6Memory, v6BaseMemory, tag4, headerMemory, familyWord, if_pos, if_neg,
      reduceCtorEq, written_byte, cleared_byte, lo, hi, oct0, oct1, oct2, oct3,
      Nat.reduceAdd, Nat.reduceSub, false_and, true_and]
    <;> simp [encoded, profileABI, Discv5.ShellSockaddr.header, Vector.getElem_toArray, getElem!_pos] <;> rfl

theorem ipv6_bytes (profile : Profile) (s : Cpu) (e : EthLib.Networking.Enr.Endpoint 16) (p : UInt16)
    (layout : Encoded s (.ipv6 e p)) (i : Nat) (bound : i < 32) :
    (v6Memory profile s).read (output s + BitVec.ofNat 64 i) =
      ((encoded (profileABI profile) true e.ip p 8 false).byte i).toBitVec := by
  obtain ⟨_, tag6, port, ip⟩ := layout
  have lo := network_octet s p port 0 (by decide)
  have hi := network_octet s p port 1 (by decide)
  have oct0 := (read64_byte s.mem (input s) 16 0 (by decide)).trans (ip 0)
  have oct1 := (read64_byte s.mem (input s) 16 1 (by decide)).trans (ip 1)
  have oct2 := (read64_byte s.mem (input s) 16 2 (by decide)).trans (ip 2)
  have oct3 := (read64_byte s.mem (input s) 16 3 (by decide)).trans (ip 3)
  have oct4 := (read64_byte s.mem (input s) 16 4 (by decide)).trans (ip 4)
  have oct5 := (read64_byte s.mem (input s) 16 5 (by decide)).trans (ip 5)
  have oct6 := (read64_byte s.mem (input s) 16 6 (by decide)).trans (ip 6)
  have oct7 := (read64_byte s.mem (input s) 16 7 (by decide)).trans (ip 7)
  have oct8 := (read64_byte s.mem (input s) 24 0 (by decide)).trans (ip 8)
  have oct9 := (read64_byte s.mem (input s) 24 1 (by decide)).trans (ip 9)
  have oct10 := (read64_byte s.mem (input s) 24 2 (by decide)).trans (ip 10)
  have oct11 := (read64_byte s.mem (input s) 24 3 (by decide)).trans (ip 11)
  have oct12 := (read64_byte s.mem (input s) 24 4 (by decide)).trans (ip 12)
  have oct13 := (read64_byte s.mem (input s) 24 5 (by decide)).trans (ip 13)
  have oct14 := (read64_byte s.mem (input s) 24 6 (by decide)).trans (ip 14)
  have oct15 := (read64_byte s.mem (input s) 24 7 (by decide)).trans (ip 15)
  split_socket_octet i using bound <;> cases profile <;>
    simp (disch := decide) only [v6Memory, v6BaseMemory, tag6, headerMemory, familyWord, if_pos, if_neg,
      reduceCtorEq, written_byte, cleared_byte, lo, hi, oct0, oct1, oct2, oct3, oct4, oct5, oct6,
      oct7, oct8, oct9, oct10, oct11, oct12, oct13, oct14, oct15,
      Nat.reduceAdd, Nat.reduceSub, false_and, true_and]
    <;> simp [encoded, profileABI, Discv5.ShellSockaddr.header, Vector.getElem_toArray, getElem!_pos] <;> rfl

end Discv5.ShellSockaddr.X86_64
