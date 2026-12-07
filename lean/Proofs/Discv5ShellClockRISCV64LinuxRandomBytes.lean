import Proofs.Discv5ShellClockRISCV64LinuxRandom

namespace Discv5.ShellClock.RISCV64.Linux

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
set_option linter.unusedSimpArgs false

private theorem writes_value (place : Placement) (buffer : Address)
    (writes : List (UInt8 × Nat)) (mem : Std.ExtHashMap Nat (BitVec 8)) (a : Address) (v : UInt8)
    (same : ∀ i b, (b, i) ∈ writes → place.backing (buffer + BitVec.ofNat 64 i) = a → b = v)
    (seen : mem[a.toNat]? = some v.toBitVec ∨ ∃ i, (v, i) ∈ writes ∧ place.backing (buffer + BitVec.ofNat 64 i) = a) :
    (writes.foldl (fun current (b, i) => current.insert (place.backing (buffer + BitVec.ofNat 64 i)).toNat b.toBitVec) mem)[a.toNat]? = some v.toBitVec := by
  induction writes generalizing mem with
  | nil => simpa using seen
  | cons write tail ih =>
    obtain ⟨byte, i⟩ := write
    let q := place.backing (buffer + BitVec.ofNat 64 i)
    rw [List.foldl_cons]
    change (tail.foldl (fun current (b, i) => current.insert (place.backing (buffer + BitVec.ofNat 64 i)).toNat b.toBitVec) (mem.insert q.toNat byte.toBitVec))[a.toNat]? = some v.toBitVec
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
          · have index : j = i := (Prod.mk.inj head).2
            exact (here (by simpa only [index] using back)).elim
          · exact Or.inr ⟨j, after, back⟩

theorem completeRandom_byte {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (random : RandomReply) (resume : Address) (i : Nat) (inside : i < random.bytes.length) :
    (dataView p (completeRandom p (entropy (destination initial)).base resume random s)).byteAt
      ((entropy (destination initial)).base + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  let buffer := (entropy (destination initial)).base
  let v := random.bytes[i]!
  let pa := p.backing (buffer + BitVec.ofNat 64 i)
  have iBound : i < 32 := by have := random.bytesBounded; omega
  have one : (v, i) ∈ random.bytes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simp [v, List.getElem?_eq_getElem, inside])
  have seen := writes_value p buffer random.bytes.zipIdx s.mem pa v
    (by
      intro j b listed back
      have found := List.mk_mem_zipIdx_iff_getElem?.mp listed
      have jFit := (List.getElem?_eq_some_iff.mp found).1
      have jBound : j < 32 := by have := random.bytesBounded; omega
      have index : j = i := by
        by_cases eq : j = i
        · exact eq
        exfalso
        apply entry.boundary.dataDistinct _ _ (Or.inr (Or.inr (entropy_in_tick entry j jBound)))
          (Or.inr (Or.inr (entropy_in_tick entry i iBound))) _ back
        intro equal
        have vals := congrArg BitVec.toNat ((BitVec.add_right_inj buffer).mp equal)
        have jb : j < 2^64 := by omega
        have ib : i < 2^64 := by omega
        simp [Nat.mod_eq_of_lt jb, Nat.mod_eq_of_lt ib] at vals
        exact eq vals
      subst j
      exact Option.some.inj (found.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp one)))
    (Or.inr ⟨i, one, rfl⟩)
  change (randomWrites p buffer random s.mem)[pa.toNat]?.getD 0 = v.toBitVec
  unfold randomWrites
  rw [seen, Option.getD_some]

end Discv5.ShellClock.RISCV64.Linux
