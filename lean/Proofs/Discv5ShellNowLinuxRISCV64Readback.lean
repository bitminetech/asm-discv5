import Proofs.Discv5ShellNowLinuxRISCV64Clock

namespace Discv5.ShellNow.LinuxRISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false

private theorem writes_value (place : Placement) (buffer : Address)
    (writes : List (Fin 16 × BitVec 8)) (mem : Std.ExtHashMap Nat (BitVec 8)) (a : Address) (v : BitVec 8)
    (same : ∀ i b, (i, b) ∈ writes → place.backing (buffer + BitVec.ofNat 64 i.val) = a → b = v)
    (seen : mem[a.toNat]? = some v ∨ ∃ i, (i, v) ∈ writes ∧ place.backing (buffer + BitVec.ofNat 64 i.val) = a) :
    (clockWrites place buffer writes mem)[a.toNat]? = some v := by
  induction writes generalizing mem with
  | nil => simpa [clockWrites] using seen
  | cons write tail ih =>
    obtain ⟨i, byte⟩ := write
    let q := place.backing (buffer + BitVec.ofNat 64 i.val)
    unfold clockWrites
    rw [List.foldl_cons]
    change (clockWrites place buffer tail (mem.insert q.toNat byte))[a.toNat]? = some v
    apply ih
    · intro j b listed back
      exact same j b (List.mem_cons_of_mem _ listed) back
    · by_cases here : q = a
      · left
        have val : byte = v := same i byte (List.mem_cons_self ..) here
        simp [Std.ExtHashMap.getElem?_insert, here, val]
      · have diff : q.toNat ≠ a.toNat := fun eq => here (BitVec.eq_of_toNat_eq eq)
        rcases seen with original | ⟨j, listed, back⟩
        · left
          simpa [Std.ExtHashMap.getElem?_insert, diff] using original
        · rcases List.mem_cons.mp listed with head | after
          · have index : j = i := (Prod.mk.inj head).1
            exact (here (by simpa only [index] using back)).elim
          · exact Or.inr ⟨j, after, back⟩

private def sampleByte (t : Timespec) (i : Fin 16) : BitVec 8 :=
  if i.val < 8 then t.seconds.extractLsb' (8 * i.val) 8 else t.nanoseconds.extractLsb' (8 * (i.val - 8)) 8

theorem successful_byte {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (sample : Timespec) (success : c.reply = .time sample) (resume : Address) (i : Fin 16) :
    (stackView place (completeClock place (timespec (sp initial)).base resume c s)).byteAt
      ((timespec (sp initial)).base + BitVec.ofNat 64 i.val) = sampleByte sample i := by
  let buffer := (timespec (sp initial)).base
  have list : c.bytes = List.ofFn (fun j => (j, sampleByte sample j)) := by
    simp only [ClockCompletion.bytes, success, sampleByte]
  have sameVA (j : Fin 16) (h : place.backing (buffer + BitVec.ofNat 64 j.val) =
      place.backing (buffer + BitVec.ofNat 64 i.val)) : j = i := by
    apply Fin.ext
    by_cases bad : j.val = i.val
    · exact bad
    exfalso
    have vdiff : buffer + BitVec.ofNat 64 j.val ≠ buffer + BitVec.ofNat 64 i.val := by
      intro eq
      have := congrArg BitVec.toNat ((BitVec.add_right_inj buffer).mp eq)
      have jl : j.val < 2^64 := by have := j.isLt; omega
      have il : i.val < 2^64 := by have := i.isLt; omega
      simp [Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at this
      exact bad this
    exact entry.ram.distinctStack _ _ (offset_in_region entry.stackExtent j.isLt)
      (offset_in_region entry.stackExtent i.isLt) vdiff h
  have value := writes_value place buffer c.bytes s.mem
    (place.backing (buffer + BitVec.ofNat 64 i.val)) (sampleByte sample i)
    (by
      intro j b listed back
      rw [list, List.mem_ofFn] at listed
      obtain ⟨k, same⟩ := listed
      have written := Prod.mk.inj same
      rw [← written.1] at back
      rw [← written.2, sameVA k back])
    (Or.inr ⟨i, by rw [list]; exact List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
  change (clockWrites place buffer c.bytes s.mem)[(place.backing (buffer + BitVec.ofNat 64 i.val)).toNat]?.getD 0 = _
  rw [value, Option.getD_some]

private theorem wordBit (m : LinuxMapping) (p : Address) (n byte i : Nat)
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

theorem mapped_word (m : LinuxMapping) (p value : Address)
    (bytes : ∀ i < 8, m.byteAt (p + BitVec.ofNat 64 i) = value.extractLsb' (8 * i) 8) :
    mappedBytes m p 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  have within : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have split : 8 * (i / 8) + i % 8 = i := by omega
  have h := wordBit m p 8 (i / 8) (i % 8) within bit
  rw [split, bytes _ within, BitVec.getLsbD_extractLsb'] at h
  simpa only [bit, decide_true, Bool.true_and, split] using h

theorem successful_timespec {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (sample : Timespec) (success : c.reply = .time sample) (resume : Address) :
    let buffer := (timespec (sp initial)).base
    let view := stackView place (completeClock place buffer resume c s)
    mappedBytes view buffer 8 = sample.seconds ∧ mappedBytes view (buffer + 8#64) 8 = sample.nanoseconds := by
  intro buffer view
  constructor
  · apply mapped_word
    intro i h
    simpa [sampleByte, h] using successful_byte (s := s) entry c sample success resume ⟨i, by omega⟩
  · apply mapped_word
    intro i h
    have inside : 8 + i < 16 := by omega
    have field := successful_byte (s := s) entry c sample success resume ⟨8 + i, inside⟩
    simp only [sampleByte, show ¬8 + i < 8 by omega, if_false,
      show 8 + i - 8 = i by omega, BitVec.ofNat_add] at field
    simpa only [BitVec.add_assoc] using field

end Discv5.ShellNow.LinuxRISCV64
