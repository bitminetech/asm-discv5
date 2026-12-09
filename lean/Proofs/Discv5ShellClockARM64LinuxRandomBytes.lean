import Proofs.Discv5ShellClockARM64LinuxMemory

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
open Discv5.Model.NodeRemove.ARM64 (write8_read8_same write8_read8_other)

private theorem writes_value (buffer : Address) (writes : List (UInt8 × Nat)) (mem : Memory)
    (a : Address) (v : UInt8)
    (same : ∀ i b, (b, i) ∈ writes → buffer + BitVec.ofNat 64 i = a → b = v)
    (seen : mem.read8 a = v.toBitVec ∨ ∃ i, (v, i) ∈ writes ∧ buffer + BitVec.ofNat 64 i = a) :
    (writes.foldl (fun current (b, i) => current.write8 (buffer + BitVec.ofNat 64 i) b.toBitVec) mem).read8 a = v.toBitVec := by
  induction writes generalizing mem with
  | nil => simpa using seen
  | cons write tail ih =>
    obtain ⟨byte, i⟩ := write
    rw [List.foldl_cons]
    apply ih
    · intro j b listed back
      exact same j b (List.mem_cons_of_mem _ listed) back
    · by_cases here : buffer + BitVec.ofNat 64 i = a
      · left
        have val : byte = v := same i byte (List.mem_cons_self ..) here
        subst a
        rw [write8_read8_same, val]
      · rcases seen with original | ⟨j, listed, back⟩
        · left
          rw [write8_read8_other _ _ _ _ (Ne.symm here)]
          exact original
        · rcases List.mem_cons.mp listed with head | after
          · have index : j = i := (Prod.mk.inj head).2
            exact (here (by simpa only [index] using back)).elim
          · exact Or.inr ⟨j, after, back⟩

theorem random_memory_byte (random : RandomReply) (buffer : Address) (m : Memory)
    (i : Nat) (inside : i < random.bytes.length) :
    (randomMemory random m buffer).read8 (buffer + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  let v := random.bytes[i]!
  have one : (v, i) ∈ random.bytes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simp [v, inside])
  apply writes_value buffer random.bytes.zipIdx m _ v
  · intro j b listed back
    have found := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have jFit := (List.getElem?_eq_some_iff.mp found).1
    have index : j = i := by
      have vals := congrArg BitVec.toNat ((BitVec.add_right_inj buffer).mp back)
      have jb : j < 2^64 := by have := random.bytesBounded; omega
      have ib : i < 2^64 := by have := random.bytesBounded; omega
      simpa [Nat.mod_eq_of_lt jb, Nat.mod_eq_of_lt ib] using vals
    subst j
    exact Option.some.inj (found.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp one))
  · exact Or.inr ⟨i, one, rfl⟩

end Discv5.ShellClock.ARM64.Linux
