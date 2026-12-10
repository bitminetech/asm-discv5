import Proofs.Discv5ShellClockX86_64WindowsSavedMemory

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)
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
    (i : Nat) (inside : i < random.bytes.length) :
    (random.writeEntropy buffer m).read (buffer + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec := by
  let v := random.bytes[i]!
  have one : (v, i) ∈ random.bytes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by simp [v, inside])
  apply writes_value buffer random.bytes.zipIdx m _ v
  · intro j b listed back
    have found := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have jFit := (List.getElem?_eq_some_iff.mp found).1
    have index : j = i := by
      have vals := congrArg BitVec.toNat ((BitVec.add_right_inj buffer).mp back)
      have jb : j < 2^64 := by have := random.bounded; omega
      have ib : i < 2^64 := by have := random.bounded; omega
      simpa [Nat.mod_eq_of_lt jb, Nat.mod_eq_of_lt ib] using vals
    subst j
    exact Option.some.inj (found.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp one))
  · exact Or.inr ⟨i, one, rfl⟩


theorem random_payload {s t : Cpu} (api : Val) (r : RandomCompletion) (live : t.ms = none)
    (i : Nat) (inside : i < r.bytes.length) :
    (returned api r s t).mem.read (output s + 8#64 + BitVec.ofNat 64 i) = r.bytes[i]!.toBitVec := by
  have dest : (ready api s t).regs.rdx = output s + 8#64 := by
    simpa [ready, called, Cpu.setRip, Cpu.push, CallPermitted] using (called_permitted s t live).2.1
  change (r.writeEntropy (ready api s t).regs.rdx (r.writeHome (ready api s t).regs.rsp (ready api s t).mem)).read _ = _
  rw [dest]
  exact random_memory_byte r _ _ i inside

theorem entropy_prefix_outside (r : RandomCompletion) (base a : Val) (m : Mem)
    (outside : ∀ i < r.bytes.length, base + BitVec.ofNat 64 i ≠ a) :
    (r.writeEntropy base m).read a = m.read a := by
  unfold RandomCompletion.writeEntropy
  have each : ∀ pair ∈ r.bytes.zipIdx, base + BitVec.ofNat 64 pair.2 ≠ a := by
    rintro ⟨byte, i⟩ member
    have found := List.mk_mem_zipIdx_iff_getElem?.mp member
    exact outside i (List.getElem?_eq_some_iff.mp found).1
  generalize r.bytes.zipIdx = writes at *
  induction writes generalizing m with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih _ (fun pair member => each pair (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (each head (List.mem_cons_self ..)))

theorem returned_tick_except {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) {a : Val} (tickByte : (tick s).Contains a)
    (outsideEntropy : ∀ i < r.bytes.length, output s + 8#64 + BitVec.ofNat 64 i ≠ a) :
    (returned rngAPI r s t).mem.read a = (t.mem.writeSize .q (output s) t.regs.rax).read a := by
  have outsideFrame : ¬(frame s.regs.rsp).Contains a := entry.tickFrameApart a tickByte
  have dest : (ready rngAPI s t).regs.rdx = output s + 8#64 := by
    simpa [ready, called, Cpu.setRip, Cpu.push, CallPermitted] using (called_permitted s t live).2.1
  have sp : (ready rngAPI s t).regs.rsp = s.regs.rsp - 96#64 := by
    simp [ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
      Cpu.setReg, Cpu.setRip, Cpu.push, Regs.set, Regs.get, Value.writeView, stack, BitVec.sub_sub]
  change (r.writeEntropy (ready rngAPI s t).regs.rdx
    (r.writeHome (ready rngAPI s t).regs.rsp (ready rngAPI s t).mem)).read a = _
  rw [dest, sp, entropy_prefix_outside _ _ _ _ outsideEntropy, home_outside]
  · change ((argFlags s t).mem.writeSize .q ((argFlags s t).regs.rsp - 8#64) (s.rip + 58#64)).read a = _
    have asp : (argFlags s t).regs.rsp = t.regs.rsp := by
      simp [argFlags, argLength, argPointer, zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
    rw [asp, stack]
    have addr : s.regs.rsp - 88#64 - 8#64 = Discv5.Bucket.X86_64.spillAddress s 12 := by
      simp [Discv5.Bucket.X86_64.spillAddress, BitVec.sub_sub]
    rw [addr, (setup_facts s t live).2.2.2.2.2.2.2.1]
    unfold Mem.writeSize
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i hi eq
    exact outsideFrame (eq ▸ slot_inside entry (n := 12) (by decide) (by decide) hi)
  · intro i hi eq
    exact outsideFrame (eq ▸ home_inside entry i hi)

theorem random_timestamp {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) :
    (returned rngAPI r s t).mem.readSize .q (output s) = t.regs.rax := by
  calc
    _ = (t.mem.writeSize .q (output s) t.regs.rax).readSize .q (output s) := by
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro j hj
      have inside : (tick s).Contains (output s + BitVec.ofNat 64 j) := by
        apply region_offset _ (entry.valid (tick s) (by simp))
        change j < 8 at hj
        change j < 40
        omega
      apply returned_tick_except entry r live stack inside
      intro i hi eq
      have add : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      rw [add] at eq
      have ne := congrArg BitVec.toNat ((BitVec.add_right_inj (output s)).mp eq)
      simp only [BitVec.toNat_ofNat] at ne
      have bound := r.bounded
      rw [Nat.mod_eq_of_lt (by omega : i+8 < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64)] at ne
      omega
    _ = _ := Discv5.Bucket.X86_64.read_write_word _ _ _

theorem random_untouched {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {clock : Discv5.ShellNow.X86_64.Windows.Completion}
    {events : List Discv5.ShellNow.X86_64.Windows.Observation} (entry : Entry g clockAPI rngAPI s)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    (finished : Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock (childEntry s) t events)
    (r : RandomCompletion) (i : Nat) (after : r.bytes.length ≤ i) (fit : i < 32) :
    (returned rngAPI r s t).mem.read (output s + 8#64 + BitVec.ofNat 64 i) =
      s.mem.read (output s + 8#64 + BitVec.ofNat 64 i) := by
  have facts := child_preserved entry clock checked finished
  have inside := tick_entropy_inside entry i fit
  have apart (j : Nat) (hj : j < 8) : output s + 8#64 + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j := by
    intro eq
    have add : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [add] at eq
    have ne := congrArg BitVec.toNat ((BitVec.add_right_inj (output s)).mp eq)
    simp only [BitVec.toNat_ofNat] at ne
    rw [Nat.mod_eq_of_lt (by omega : i+8 < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64)] at ne
    omega
  have outside : ∀ j < r.bytes.length, output s + 8#64 + BitVec.ofNat 64 j ≠ output s + 8#64 + BitVec.ofNat 64 i := by
    intro j hj eq
    have ne := congrArg BitVec.toNat ((BitVec.add_right_inj (output s + 8#64)).mp eq)
    simp only [BitVec.toNat_ofNat] at ne
    rw [Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : i < 2^64)] at ne
    omega
  rw [returned_tick_except entry r facts.1 facts.2.2.1 inside outside]
  unfold Mem.writeSize
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact facts.2.2.2.2.2.2 _ (entry.tickChildApart _ inside) (entry.tickFrameApart _ inside)
  · intro j hj
    exact apart j hj

end Discv5.ShellClock.X86_64.Windows
