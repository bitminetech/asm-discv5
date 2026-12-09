import Proofs.Discv5ShellClockX86_64LinuxRandomMemory

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem writes_value (buffer : Val) (writes : List (UInt8 × Nat)) (mem : Mem)
    (a : Val) (v : UInt8)
    (same : ∀ i b, (b, i) ∈ writes → buffer + BitVec.ofNat 64 i = a → b = v)
    (seen : mem.read a = v.toBitVec ∨ ∃ i, (v, i) ∈ writes ∧ buffer + BitVec.ofNat 64 i = a) :
    (writes.foldl (fun current (b, i) => current.write (buffer + BitVec.ofNat 64 i) b.toBitVec) mem).read a = v.toBitVec := by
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
        rw [Mem.read_write_same, val]
      · rcases seen with original | ⟨j, listed, back⟩
        · left
          rw [Mem.read_write_ne _ _ _ _ (Ne.symm here)]
          exact original
        · rcases List.mem_cons.mp listed with head | after
          · have index : j = i := (Prod.mk.inj head).2
            exact (here (by simpa only [index] using back)).elim
          · exact Or.inr ⟨j, after, back⟩

theorem random_memory_byte (random : RandomCompletion) (buffer : Val) (m : Mem)
    (i : Nat) (inside : i < random.reply.bytes.length) :
    (random.writeMemory buffer m).read (buffer + BitVec.ofNat 64 i) = random.reply.bytes[i]!.toBitVec := by
  let v := random.reply.bytes[i]!
  have one : (v, i) ∈ random.reply.bytes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simp [v, inside])
  apply writes_value buffer random.reply.bytes.zipIdx m _ v
  · intro j b listed back
    have found := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have jFit := (List.getElem?_eq_some_iff.mp found).1
    have index : j = i := by
      have vals := congrArg BitVec.toNat ((BitVec.add_right_inj buffer).mp back)
      have jb : j < 2^64 := by have := random.reply.bytesBounded; omega
      have ib : i < 2^64 := by have := random.reply.bytesBounded; omega
      simpa [Nat.mod_eq_of_lt jb, Nat.mod_eq_of_lt ib] using vals
    subst j
    exact Option.some.inj (found.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp one))
  · exact Or.inr ⟨i, one, rfl⟩

theorem random_timestamp {s t : Cpu}
    (r : RandomCompletion) (live : t.ms = none) :
    (completeRandom r (argNumber s t)).mem.readSize .q (output s) = t.regs.rax := by
  have facts := setup_facts s t live
  calc
    _ = (stored s t).mem.readSize .q (output s) := by
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro j bound
      change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read _ = _
      rw [facts.2.2.2.2.2.2.2.2.1, random_outside]
      · rw [facts.2.2.2.2.2.2.2.1]
      · intro i fit eq
        have add : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
        rw [add] at eq
        have ne := congrArg BitVec.toNat ((BitVec.add_right_inj (output s)).mp eq)
        simp only [BitVec.toNat_ofNat] at ne
        rw [Nat.mod_eq_of_lt (by omega : i+8 < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64)] at ne
        omega
    _ = _ := by
      change (t.mem.writeSize .q (output s) t.regs.rax).readSize .q (output s) = _
      exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem random_payload {s t : Cpu} (r : RandomCompletion) (live : t.ms = none)
    (i : Nat) (inside : i < r.reply.bytes.length) :
    (completeRandom r (argNumber s t)).mem.read (output s + 8#64 + BitVec.ofNat 64 i) = r.reply.bytes[i]!.toBitVec := by
  have facts := setup_facts s t live
  change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read _ = _
  rw [facts.2.2.2.2.2.2.2.2.1]
  exact random_memory_byte r _ _ i inside

end Discv5.ShellClock.X86_64.Linux
