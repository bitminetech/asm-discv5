import Proofs.Discv5ShellSockaddrARM64LinuxIPv6

namespace Discv5.ShellSockaddr.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

private theorem read8_write8 (m : Memory) (a b : Address) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Memory.read8 Memory.write8
  by_cases h : b = a <;> simp [h]

private theorem offset_eq (base offset other : Address) :
    (base + offset = base + other) ↔ offset = other :=
  BitVec.add_right_inj base

private theorem octet_cases {i : Nat} (bound : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega

local macro "split_octet " i:ident " using " h:ident : tactic =>
  `(tactic| rcases octet_cases $h with
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
       eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst $i)

theorem zeroed (s : State) (i : Nat) (bound : i < 32) :
    (cleared s).mem.read8 (output s + BitVec.ofNat 64 i) = 0#8 := by
  have eq : (cleared s).mem = (((s.mem.write64 (output s) 0).write64
    (output s + 8#64) 0).write64 (output s + 16#64) 0).write64 (output s + 24#64) 0 := rfl
  rw [eq]
  split_octet i using bound <;>
    simp [Memory.write64, read8_write8, BitVec.add_assoc, ← offset_eq]

private theorem packedPort (s : State) (p : UInt16)
    (same : inputPort s = p.toBitVec.zeroExtend 64) :
    (reversedPort s).truncate 16 = p.toBitVec.extractLsb' 0 8 ++ p.toBitVec.extractLsb' 8 8 := by
  unfold reversedPort
  rw [same]
  let word := p.toBitVec
  change (((rev16_64 (word.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16 =
    word.extractLsb' 0 8 ++ word.extractLsb' 8 8
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [rev16_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases first : i < 8
  · simp [first, bound, show i < 64 by omega, show i < 32 by omega, show 8+i < 64 by omega]
  · simp [first, bound, show i < 64 by omega, show i < 32 by omega, show i-8 < 64 by omega, show i-8 < 8 by omega]

theorem ipv4_bytes (s : State) (e : EthLib.Networking.Enr.Endpoint 4) (port : UInt16)
    (layout : Encoded s (.ipv4 e port)) (i : Nat) (bound : i < 32) :
    (v4Memory s).read8 (output s + BitVec.ofNat 64 i) =
      ((encoded .linux false e.ip port 4 false).byte i).toBitVec := by
  obtain ⟨_, _, word, ip, _⟩ := layout
  have swapped := packedPort s port word
  have oct0 : s.mem.read8 (input s + 16#64) = e.ip[0].toBitVec := ip 0
  have oct1 : s.mem.read8 (input s + 17#64) = e.ip[1].toBitVec := ip 1
  have oct2 : s.mem.read8 (input s + 18#64) = e.ip[2].toBitVec := ip 2
  have oct3 : s.mem.read8 (input s + 19#64) = e.ip[3].toBitVec := ip 3
  split_octet i using bound <;>
    simp [v4Memory, encoded, header, networkPort, swapped, Memory.write16, Memory.write32,
      read8_write8, Memory.read32, BitVec.add_zero, BitVec.add_assoc, ← offset_eq,
      BitVec.extractLsb'_append_eq_ite, zeroed, oct0, oct1, oct2, oct3] <;>
    (repeat first
      | rfl
      | rw [BitVec.extractLsb'_append_eq_right]
      | rw [BitVec.extractLsb'_append_eq_left]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | decide)

theorem mapped_bytes (s : State) (e : EthLib.Networking.Enr.Endpoint 4) (port : UInt16)
    (layout : Encoded s (.ipv4 e port)) (i : Nat) (bound : i < 32) :
    (v6Memory s).read8 (output s + BitVec.ofNat 64 i) =
      ((encoded .linux true e.ip port 20 true).byte i).toBitVec := by
  obtain ⟨_, tag4, word, ip, _⟩ := layout
  have swapped := packedPort s port word
  have oct0 : s.mem.read8 (input s + 16#64) = e.ip[0].toBitVec := ip 0
  have oct1 : s.mem.read8 (input s + 17#64) = e.ip[1].toBitVec := ip 1
  have oct2 : s.mem.read8 (input s + 18#64) = e.ip[2].toBitVec := ip 2
  have oct3 : s.mem.read8 (input s + 19#64) = e.ip[3].toBitVec := ip 3
  split_octet i using bound <;>
    simp [v6Memory, v6Header, tag4, encoded, header, networkPort, swapped, Memory.write16,
      Memory.write32, read8_write8, Memory.read32, BitVec.add_zero, BitVec.add_assoc,
      ← offset_eq, BitVec.extractLsb'_append_eq_ite, zeroed, oct0, oct1, oct2, oct3] <;>
    (repeat first
      | rfl
      | rw [BitVec.extractLsb'_append_eq_right]
      | rw [BitVec.extractLsb'_append_eq_left]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | decide)

theorem ipv6_bytes (s : State) (e : EthLib.Networking.Enr.Endpoint 16) (port : UInt16)
    (layout : Encoded s (.ipv6 e port)) (i : Nat) (bound : i < 32) :
    (v6Memory s).read8 (output s + BitVec.ofNat 64 i) =
      ((encoded .linux true e.ip port 8 false).byte i).toBitVec := by
  obtain ⟨_, tag6, word, ip⟩ := layout
  have swapped := packedPort s port word
  have oct0 : s.mem.read8 (input s + 16#64) = e.ip[0].toBitVec := ip 0
  have oct1 : s.mem.read8 (input s + 17#64) = e.ip[1].toBitVec := ip 1
  have oct2 : s.mem.read8 (input s + 18#64) = e.ip[2].toBitVec := ip 2
  have oct3 : s.mem.read8 (input s + 19#64) = e.ip[3].toBitVec := ip 3
  have oct4 : s.mem.read8 (input s + 20#64) = e.ip[4].toBitVec := ip 4
  have oct5 : s.mem.read8 (input s + 21#64) = e.ip[5].toBitVec := ip 5
  have oct6 : s.mem.read8 (input s + 22#64) = e.ip[6].toBitVec := ip 6
  have oct7 : s.mem.read8 (input s + 23#64) = e.ip[7].toBitVec := ip 7
  have oct8 : s.mem.read8 (input s + 24#64) = e.ip[8].toBitVec := ip 8
  have oct9 : s.mem.read8 (input s + 25#64) = e.ip[9].toBitVec := ip 9
  have oct10 : s.mem.read8 (input s + 26#64) = e.ip[10].toBitVec := ip 10
  have oct11 : s.mem.read8 (input s + 27#64) = e.ip[11].toBitVec := ip 11
  have oct12 : s.mem.read8 (input s + 28#64) = e.ip[12].toBitVec := ip 12
  have oct13 : s.mem.read8 (input s + 29#64) = e.ip[13].toBitVec := ip 13
  have oct14 : s.mem.read8 (input s + 30#64) = e.ip[14].toBitVec := ip 14
  have oct15 : s.mem.read8 (input s + 31#64) = e.ip[15].toBitVec := ip 15
  split_octet i using bound <;>
    simp [v6Memory, v6Header, tag6, encoded, header, networkPort, swapped, Memory.write16,
      Memory.write64, read8_write8, Memory.read64, BitVec.add_zero, BitVec.add_assoc,
      ← offset_eq, BitVec.extractLsb'_append_eq_ite, zeroed,
      oct0, oct1, oct2, oct3, oct4, oct5, oct6, oct7, oct8, oct9, oct10, oct11, oct12, oct13, oct14, oct15] <;>
    (repeat first
      | rfl
      | rw [BitVec.extractLsb'_append_eq_right]
      | rw [BitVec.extractLsb'_append_eq_left]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | decide)

end Discv5.ShellSockaddr.ARM64.Linux
