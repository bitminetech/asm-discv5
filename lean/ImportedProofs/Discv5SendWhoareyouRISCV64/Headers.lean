import ImportedProofs.Discv5SendWhoareyouRISCV64.Fragments
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserWrapper

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (read64_write64 write64_keeps_slot)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 20000
attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64

set_option maxHeartbeats 500000

private theorem separateSlots (m : Arm64.Memory) (base : Addr) (target write : Nat) (value : Addr)
    (separated : target + 8 ≤ write ∨ write + 8 ≤ target)
    (bound : target < 128 ∧ write < 128) :
    (m.write64 (base + BitVec.ofNat 64 write) value).read64 (base + BitVec.ofNat 64 target) =
      m.read64 (base + BitVec.ofNat 64 target) := by
  apply write64_keeps_slot m base target write value separated
  omega

theorem header_words (s : CPU) :
    let work := s.reg 10#5 + 11016#64
    let m := (Fragment.header.run s).mem
    m.read64 (work + 0#64) = 72#64 ∧ m.read64 (work + 8#64) = 24#64 ∧
    m.read64 (work + 16#64) = 47#64 ∧ m.read64 (work + 80#64) = 72#64 ∧
    m.read64 (work + 88#64) = 24#64 ∧ m.read64 (work + 96#64) = 0#64 := by
  dsimp only
  rw [header_bytes]
  generalize s.reg 10#5 + 11016#64 = work
  generalize savedMemory s = m
  rw [show (m.write64 (work + 16#64) 47#64).write64 work 72#64 =
    (m.write64 (work + 16#64) 47#64).write64 (work + 0#64) 72#64 by rw [BitVec.add_zero]]
  let store (m : Arm64.Memory) (offset : Nat) (v : Addr) := m.write64 (work + BitVec.ofNat 64 offset) v
  let read (m : Arm64.Memory) (offset : Nat) := m.read64 (work + BitVec.ofNat 64 offset)
  let result := store (store (store (store (store (store m 16 47) 0 72) 8 24) 96 0) 80 72) 88 24
  change read result 0 = 72 ∧ read result 8 = 24 ∧ read result 16 = 47 ∧
    read result 80 = 72 ∧ read result 88 = 24 ∧ read result 96 = 0
  have miss (ram : Arm64.Memory) (target write : Nat) (value : Addr)
      (apart : target + 8 ≤ write ∨ write + 8 ≤ target) (small : target < 128 ∧ write < 128) :
      read (store ram write value) target = read ram target :=
    separateSlots ram work target write value apart small
  have hit (ram : Arm64.Memory) (offset : Nat) (value : Addr) :
      read (store ram offset value) offset = value := read64_write64 _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [result]
    rw [miss _ 0 88 _ (by decide) (by decide), miss _ 0 80 _ (by decide) (by decide), miss _ 0 96 _ (by decide) (by decide), miss _ 0 8 _ (by decide) (by decide), hit _ 0]
  · dsimp only [result]
    rw [miss _ 8 88 _ (by decide) (by decide), miss _ 8 80 _ (by decide) (by decide), miss _ 8 96 _ (by decide) (by decide), hit _ 8]
  · dsimp only [result]
    rw [miss _ 16 88 _ (by decide) (by decide), miss _ 16 80 _ (by decide) (by decide), miss _ 16 96 _ (by decide) (by decide), miss _ 16 8 _ (by decide) (by decide), miss _ 16 0 _ (by decide) (by decide), hit _ 16]
  · dsimp only [result]
    rw [miss _ 80 88 _ (by decide) (by decide), hit _ 80]
  · dsimp only [result]
    rw [hit _ 88]
  · dsimp only [result]
    rw [miss _ 96 88 _ (by decide) (by decide), miss _ 96 80 _ (by decide) (by decide), hit _ 96]

theorem packet_words (s : CPU) :
    let packet := s.reg 26#5 + 6776#64
    let m := (Fragment.iv.run s).mem
    m.read64 (packet + 0#64) = 1304#64 ∧ m.read64 (packet + 8#64) = 24#64 ∧
      m.read64 (packet + 16#64) = 63#64 := by
  dsimp only
  rw [iv_bytes]
  generalize s.reg 26#5 + 6776#64 = packet
  generalize s.mem = m
  rw [show (m.write64 (packet + 16#64) 63#64).write64 packet 1304#64 =
    (m.write64 (packet + 16#64) 63#64).write64 (packet + 0#64) 1304#64 by rw [BitVec.add_zero]]
  let store (m : Arm64.Memory) (offset : Nat) (v : Addr) := m.write64 (packet + BitVec.ofNat 64 offset) v
  let read (m : Arm64.Memory) (offset : Nat) := m.read64 (packet + BitVec.ofNat 64 offset)
  let result := store (store (store m 16 63) 0 1304) 8 24
  change read result 0 = 1304 ∧ read result 8 = 24 ∧ read result 16 = 63
  have miss (ram : Arm64.Memory) (target write : Nat) (value : Addr)
      (apart : target + 8 ≤ write ∨ write + 8 ≤ target) (small : target < 128 ∧ write < 128) :
      read (store ram write value) target = read ram target :=
    separateSlots ram packet target write value apart small
  have hit (ram : Arm64.Memory) (offset : Nat) (value : Addr) :
      read (store ram offset value) offset = value := read64_write64 _ _ _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [result]
    rw [miss _ 0 8 _ (by decide) (by decide), hit _ 0]
  · dsimp only [result]
    rw [hit _ 8]
  · dsimp only [result]
    rw [miss _ 16 8 _ (by decide) (by decide), miss _ 16 0 _ (by decide) (by decide), hit _ 16]

private theorem offset_mod_eight {base : Addr} (aligned : base.toNat % 8 = 0)
    {offset : Nat} (eight : offset % 8 = 0) :
    (base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, eight]

private theorem grant_word {s : CPU} {base : Addr} {extent off : Nat}
    (aligned : base.toNat % 8 = 0) (offset : off % 8 = 0)
    (legal : off + 8 ≤ extent) (writable : s.mem.canWrite base extent = true) :
    (Access.write (base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨offset_mod_eight aligned offset, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp writable _ (by omega)

theorem header_data_grants (s : CPU)
    (stackAligned : (s.reg 2#5 - 112#64).toNat % 8 = 0)
    (scratchAligned : (s.reg 10#5).toNat % 8 = 0)
    (stack : s.mem.canWrite (s.reg 2#5 - 112#64) 112 = true)
    (scratch : s.mem.canWrite (s.reg 10#5) 11168 = true) :
    ∀ a ∈ Fragment.header.data s, a.permitted s.mem = true := by
  rw [header_data]
  intro a member
  dsimp only at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | exact grant_word stackAligned (by decide) (by decide) stack
                  | exact grant_word scratchAligned (by decide) (by decide) scratch

theorem packet_data_grants (s : CPU)
    (scratchAligned : (s.reg 26#5).toNat % 8 = 0)
    (scratch : s.mem.canWrite (s.reg 26#5) 6800 = true) :
    ∀ a ∈ Fragment.iv.data s, a.permitted s.mem = true := by
  rw [iv_data]
  intro a member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact grant_word scratchAligned (by decide) (by decide) scratch

end Discv5.SendWhoareyou.RISCV64
