import Proofs.Discv5ShellClockX86_64LinuxRandomSetup

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem writes_outside (base : Val) (m : Mem) (writes : List (UInt8 × Nat))
    (a : Val) (outside : ∀ pair ∈ writes, base + BitVec.ofNat 64 pair.2 ≠ a) :
    (writes.foldl (fun memory (byte, i) => memory.write (base + BitVec.ofNat 64 i) byte.toBitVec) m).read a = m.read a := by
  induction writes generalizing m with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih _ (fun pair member => outside pair (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (outside head (List.mem_cons_self ..)))

theorem random_outside (r : RandomCompletion) (base a : Val) (m : Mem)
    (outside : ∀ i < 32, base + BitVec.ofNat 64 i ≠ a) :
    (r.writeMemory base m).read a = m.read a := by
  unfold RandomCompletion.writeMemory
  apply writes_outside
  rintro ⟨byte, i⟩ member
  have found := List.mk_mem_zipIdx_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have bound := r.reply.bytesBounded
  exact outside i (by omega)

theorem random_stable {g : Grants} {s t : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (live : t.ms = none) (stable : CodeStable s t) :
    CodeStable s (completeRandom r (argNumber s t)) := by
  intro a code
  have facts := setup_facts s t live
  change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read a = s.mem.read a
  rw [facts.2.2.2.2.2.2.2.2.1]
  rw [random_outside]
  · rw [facts.2.2.2.2.2.2.2.1]
    exact stored_stable entry stable a code
  · intro i bound eq
    have hi : (tick s).Contains (output s + BitVec.ofNat 64 (i+8)) := by
      apply Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid
      change i + 8 < 40
      omega
    have addr : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [addr] at eq
    exact (entry.codeApart (tick s) (by simp)).1 a code (eq ▸ hi)

theorem output_stack {g : Grants} {s t : Cpu} (entry : Entry g s) {a : Val}
    (inside : (frame s.regs.rsp).Contains a) : (stored s t).mem.read a = t.mem.read a := by
  change (t.mem.writeSize .q (output s) t.regs.rax).read a = t.mem.read a
  unfold Mem.writeSize
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i fit eq
  have within : (tick s).Contains (output s + BitVec.ofNat 64 i) := by
    apply Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid
    change i < 40
    change i < 8 at fit
    omega
  exact entry.frameTickApart a inside (eq ▸ within)

theorem random_stack {g : Grants} {s t : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (live : t.ms = none) {a : Val} (inside : (frame s.regs.rsp).Contains a) :
    (completeRandom r (argNumber s t)).mem.read a = t.mem.read a := by
  have facts := setup_facts s t live
  change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read a = t.mem.read a
  rw [facts.2.2.2.2.2.2.2.2.1, random_outside]
  · rw [facts.2.2.2.2.2.2.2.1]
    exact output_stack entry inside
  · intro i bound eq
    have hit : (tick s).Contains (output s + BitVec.ofNat 64 (i+8)) := by
      apply Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid
      change i + 8 < 40
      omega
    have addr : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [addr] at eq
    exact entry.frameTickApart a inside (eq ▸ hit)

theorem random_saved_word {g : Grants} {s t : Cpu} {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    {events : List Discv5.ShellNow.X86_64.Linux.Observation} (entry : Entry g s)
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events)
    (r : RandomCompletion) {i : Nat} (used : i < 6) :
    (completeRandom r (argNumber s t)).mem.readSize .q (Discv5.Bucket.X86_64.spillAddress s (i+1)) =
      s.regs.get (Discv5.Bucket.X86_64.spillRegister i) := by
  rw [← child_saved_word entry finished used]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j bound
  apply random_stack entry r (child_returned entry finished).1
  exact slot_inside entry (by omega) (by omega) bound

theorem child_return_memory {g : Grants} {s t : Cpu} {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    {events : List Discv5.ShellNow.X86_64.Linux.Observation} (entry : Entry g s)
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events) :
    t.mem.readSize .q s.regs.rsp = continuation s := by
  unfold continuation
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i fit
  have addr : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    apply Discv5.ENREndpoint.X86_64.region_offset _ entry.returnValid
    exact fit
  exact (child_returned entry finished).2.2.2.2.2.2 _ (entry.returnFrameApart _ addr)

theorem random_return_memory {g : Grants} {s t : Cpu} {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    {events : List Discv5.ShellNow.X86_64.Linux.Observation} (entry : Entry g s)
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events)
    (r : RandomCompletion) :
    (completeRandom r (argNumber s t)).mem.readSize .q s.regs.rsp = continuation s := by
  rw [← child_return_memory entry finished]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j fit
  have addr : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 j) := by
    apply Discv5.ENREndpoint.X86_64.region_offset _ entry.returnValid
    exact fit
  have facts := setup_facts s t (child_returned entry finished).1
  change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read _ = _
  rw [facts.2.2.2.2.2.2.2.2.1, random_outside]
  · rw [facts.2.2.2.2.2.2.2.1]
    change (t.mem.writeSize .q (output s) t.regs.rax).read _ = _
    unfold Mem.writeSize
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i bound eq
    have hit : (tick s).Contains (output s + BitVec.ofNat 64 i) := by
      apply Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid
      change i < 40
      change i < 8 at bound
      omega
    exact entry.returnTickApart _ addr (eq ▸ hit)
  · intro i bound eq
    have hit : (tick s).Contains (output s + BitVec.ofNat 64 (i+8)) := by
      apply Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid
      change i + 8 < 40
      omega
    have add : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [add] at eq
    exact entry.returnTickApart _ addr (eq ▸ hit)

theorem random_memory_outside {g : Grants} {s t : Cpu} {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    {events : List Discv5.ShellNow.X86_64.Linux.Observation} (entry : Entry g s)
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events)
    (r : RandomCompletion) {a : Val} (outsideFrame : ¬(frame s.regs.rsp).Contains a)
    (outsideTick : ¬(tick s).Contains a) :
    (completeRandom r (argNumber s t)).mem.read a = s.mem.read a := by
  have facts := setup_facts s t (child_returned entry finished).1
  change (r.writeMemory (argNumber s t).regs.rdi (argNumber s t).mem).read a = _
  rw [facts.2.2.2.2.2.2.2.2.1, random_outside]
  · rw [facts.2.2.2.2.2.2.2.1]
    change (t.mem.writeSize .q (output s) t.regs.rax).read a = _
    unfold Mem.writeSize
    rw [Discv5.Bucket.X86_64.writeN_outside, (child_returned entry finished).2.2.2.2.2.2 a outsideFrame]
    intro i fit eq
    apply outsideTick
    have hit := Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid i (by change i < 40; change i < 8 at fit; omega)
    exact eq ▸ hit
  · intro i fit eq
    apply outsideTick
    have hit := Discv5.ENREndpoint.X86_64.region_offset _ entry.tickValid (i+8) (by change i+8 < 40; omega)
    have add : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [add] at eq
    exact eq ▸ hit

end Discv5.ShellClock.X86_64.Linux
