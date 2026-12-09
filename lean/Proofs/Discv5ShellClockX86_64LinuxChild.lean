import Proofs.Discv5ShellClockX86_64LinuxCall
import Equal.Discv5ShellNowX86_64Linux

namespace Discv5.ShellClock.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillAddress spills writeN_outside read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def callMemory (s : Cpu) : Mem :=
  (spills s 6).writeSize .q (spillAddress s 8) (s.rip + 27#64)

theorem child_mem {g : Grants} {s : Cpu} (entry : Entry g s) :
    (childEntry s).mem = callMemory s := by
  change (initialized s).mem.writeSize .q ((initialized s).regs.rsp - 8#64) (s.rip + 27#64) = _
  rw [(prepared_facts entry).2.2.2.2.2.2.2.2.1,
      (prepared_facts entry).2.2.2.2.2.2.2.2.2.2.2, Discv5.Bucket.X86_64.spill_one_less]
  rfl

theorem child_memory_outside {g : Grants} {s : Cpu} (entry : Entry g s)
    {a : Val} (outside : ¬(frame s.regs.rsp).Contains a) :
    (childEntry s).mem.read a = s.mem.read a := by
  rw [child_mem entry]
  unfold callMemory Mem.writeSize
  rw [writeN_outside, spills_outside entry 6 (by decide) outside]
  intro i hi eq
  exact outside (eq ▸ slot_inside entry (n := 8) (by decide) (by decide) hi)

theorem child_continuation {g : Grants} {s : Cpu} (entry : Entry g s) :
    Discv5.ShellNow.X86_64.Linux.continuation (childEntry s) = s.rip + 27#64 := by
  unfold Discv5.ShellNow.X86_64.Linux.continuation
  rw [child_mem entry, child_stack entry]
  exact read_write_word _ _ _

theorem child_loaded {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∀ i < Discv5.ShellNow.X86_64.Linux.image.length,
      (childEntry s).mem.read ((childEntry s).rip + BitVec.ofNat 64 i) =
        Discv5.ShellNow.X86_64.Linux.image[i]!.toBitVec := by
  intro i hi
  rw [child_pc, child_memory_outside entry]
  · exact entry.childLoaded i hi
  · intro inside
    have code := region_offset _ entry.childCodeValid i hi
    exact (entry.codeApart _ (by simp)).2 _ code inside

theorem child_entry {g : Grants} {s : Cpu} (entry : Entry g s) :
    Discv5.ShellNow.X86_64.Linux.Entry g (childEntry s) := by
  have stackNat : (spillAddress s 8).toNat = s.regs.rsp.toNat - 64 := by
    exact BitVec.toNat_sub_of_le (by simpa using (show 64 ≤ s.regs.rsp.toNat by have := entry.stackRoom; omega))
  have low : 24 ≤ (childEntry s).regs.rsp.toNat := by
    rw [child_stack entry, stackNat]
    have := entry.stackRoom
    omega
  have frameBase : (Discv5.ShellNow.X86_64.Linux.frame (childEntry s).regs.rsp).base.toNat =
      (frame s.regs.rsp).base.toNat := by
    change ((childEntry s).regs.rsp - 24#64).toNat = (s.regs.rsp - 88#64).toNat
    rw [BitVec.toNat_sub_of_le low, child_stack entry, stackNat,
      BitVec.toNat_sub_of_le entry.stackRoom]
    simp only [BitVec.toNat_ofNat] <;> omega
  have childFrameIn (a : Val) (h : (Discv5.ShellNow.X86_64.Linux.frame (childEntry s).regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    simp only [Region.Contains] at h ⊢
    rw [frameBase] at h
    change _ ∧ a.toNat < (frame s.regs.rsp).base.toNat + 24 at h
    change _ ∧ a.toNat < (frame s.regs.rsp).base.toNat + 88
    omega
  have childSlotIn (a : Val) (h : (Discv5.ShellNow.X86_64.Linux.returnSlot (childEntry s).regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    simp only [Region.Contains] at h ⊢
    change (childEntry s).regs.rsp.toNat ≤ a.toNat ∧ a.toNat < (childEntry s).regs.rsp.toNat + 8 at h
    rw [child_stack entry, stackNat] at h
    change (s.regs.rsp - 88#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 88#64).toNat + 88
    rw [BitVec.toNat_sub_of_le entry.stackRoom]
    have := entry.stackRoom
    simp only [BitVec.toNat_ofNat] at *
    omega
  have codeResume : (text s.rip).Contains (s.rip + 27#64) :=
    region_offset _ entry.codeValid 27 (by change 27 < 79; decide)
  have childOutside : ¬(childText s.rip).Contains (s.rip + 27#64) := by
    intro h
    simp only [Region.Contains, childText, childBase] at h
    rw [BitVec.toNat_sub_of_le entry.codeRoom] at h
    have valid := entry.codeValid
    change s.rip.toNat + 79 ≤ 2^64 at valid
    simp only [BitVec.toNat_ofNat] at h
    change s.rip.toNat - 64 ≤ (s.rip + 27#64).toNat ∧ (s.rip + 27#64).toNat < s.rip.toNat - 64 + 61 at h
    rw [BitVec.toNat_add] at h
    simp only [BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have := entry.codeRoom
    omega
  refine ⟨child_loaded entry, ?_, ?_, low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (initialized s).ms = none
    exact (prepared_facts entry).2.2.1
  · rw [child_stack entry, stackNat]
    have := entry.stackAligned
    have := entry.stackRoom
    omega
  · simpa [child_pc, childText] using entry.childCodeValid
  · change (Discv5.ShellNow.X86_64.Linux.frame (childEntry s).regs.rsp).base.toNat + 24 ≤ 2^64
    rw [frameBase]
    have valid := entry.frameValid
    change (frame s.regs.rsp).base.toNat + 88 ≤ 2^64 at valid
    omega
  · change (childEntry s).regs.rsp.toNat + 8 ≤ 2^64
    rw [child_stack entry, stackNat]
    have := s.regs.rsp.isLt
    have := entry.stackRoom
    omega
  · intro a code stack
    apply (entry.codeApart (frame s.regs.rsp) (by simp)).2 a
    · simpa [child_pc, childText] using code
    · exact childFrameIn a stack
  · intro a slot stack
    simp only [Region.Contains] at slot stack
    change (childEntry s).regs.rsp.toNat ≤ a.toNat ∧ _ at slot
    change _ ∧ a.toNat < ((childEntry s).regs.rsp - 24#64).toNat + 24 at stack
    rw [BitVec.toNat_sub_of_le low] at stack
    simp only [BitVec.toNat_ofNat] at stack
    omega
  · intro a code
    apply entry.codeGrant a
    right
    simpa [child_pc, childText] using code
  · intro a h
    apply entry.readGrant a
    left
    rcases h with h | h
    · apply childFrameIn a
      simp only [Discv5.ShellNow.X86_64.Linux.timespec, Discv5.ShellNow.X86_64.Linux.frame, Region.Contains] at h ⊢
      omega
    · exact childSlotIn a h
  · intro a h
    apply entry.writeGrant a
    left
    apply childFrameIn a
    simp only [Discv5.ShellNow.X86_64.Linux.timespec, Discv5.ShellNow.X86_64.Linux.frame, Region.Contains] at h ⊢
    omega
  · rw [child_stack entry, ← Discv5.Bucket.X86_64.spill_one_less]
    have inside := slot_inside entry (n := 7) (j := 0) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at inside
    change canonical ((spillAddress s 7 - 8#64) + 8#64) = true
    rw [BitVec.sub_add_cancel]
    exact (entry.readGrant _ (Or.inl inside)).2
  · rw [child_continuation entry]
    exact ⟨(entry.codeGrant _ (Or.inl codeResume)).2, (entry.codeGrant _ (Or.inl codeResume)).1⟩
  · rw [child_pc, child_continuation entry]
    exact childOutside

theorem checked_child {g : Grants} {s : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) :
    ∃ t events, Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events ∧
      events.length ≤ 17 ∧
      (∀ other trace, Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) other trace →
        other = t ∧ trace = events) ∧
      t.regs.rax = Discv5.ShellNow.reference clock.reply ∧
      Discv5.ShellNow.X86_64.Linux.Preserved (childEntry s) t ∧
      Discv5.ShellNow.X86_64.Linux.Frame (childEntry s) t := by
  have checked := X86_64.Linux.discv5_shell_now.equal
  have valid := child_entry entry
  obtain ⟨t, events, finished, bound, unique, _⟩ := checked.termination g clock (childEntry s) valid
  exact ⟨t, events, finished, bound, unique, checked.reference g clock _ _ _ valid finished,
    checked.abi g clock _ _ _ valid finished, (checked.memorySafety g clock _ _ _ valid finished).2⟩

theorem child_returned {g : Grants} {s t : Cpu} {clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    {events : List Discv5.ShellNow.X86_64.Linux.Observation} (entry : Entry g s)
    (finished : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) t events) :
    t.ms = none ∧ t.rip = s.rip + 27#64 ∧ t.regs.rsp = spillAddress s 7 ∧
    t.regs.rbx = output s ∧ t.regs.rbp = 8#64 ∧
    t.regs.rax = Discv5.ShellNow.reference clock.reply ∧
    (∀ a, ¬(frame s.regs.rsp).Contains a → t.mem.read a = s.mem.read a) := by
  classical
  have checked := X86_64.Linux.discv5_shell_now.equal
  have valid := child_entry entry
  have preserved := checked.abi g clock _ _ _ valid finished
  have framed := (checked.memorySafety g clock _ _ _ valid finished).2
  have b := preserved.2.2.2 .rbx (by simp)
  have p := preserved.2.2.2 .rbp (by simp)
  have rb : (childEntry s).regs.rbx = output s := by
    change (initialized s).regs.rbx = _
    exact (prepared_facts entry).2.2.2.2.2.2.2.2.2.1
  have rp : (childEntry s).regs.rbp = 8#64 := by
    change (initialized s).regs.rbp = _
    exact (prepared_facts entry).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨preserved.1, ?_, ?_, ?_, ?_, checked.reference g clock _ _ _ valid finished, ?_⟩
  · rw [preserved.2.1, child_continuation entry]
  · rw [preserved.2.2.1, child_stack entry, ← Discv5.Bucket.X86_64.spill_one_less]
    exact BitVec.sub_add_cancel _ _
  · simpa [Regs.get, rb] using b
  · simpa [Regs.get, rp] using p
  · intro a outside
    rw [framed a, child_memory_outside entry outside]
    intro inside
    apply outside
    have frameOutside := (entry.codeApart (frame s.regs.rsp) (by simp)).2
    clear frameOutside
    simp only [Discv5.ShellNow.X86_64.Linux.timespec, Discv5.ShellNow.X86_64.Linux.frame,
      Region.Contains] at inside
    change (s.regs.rsp - 88#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 88#64).toNat + 88
    have low : 24 ≤ (childEntry s).regs.rsp.toNat := by
      rw [child_stack entry]
      change 24 ≤ (s.regs.rsp - 64#64).toNat
      rw [BitVec.toNat_sub_of_le (by simpa using (show 64 ≤ s.regs.rsp.toNat by have := entry.stackRoom; omega))]
      have := entry.stackRoom
      simp only [BitVec.toNat_ofNat]
      omega
    rw [BitVec.toNat_sub_of_le low, child_stack entry] at inside
    change (s.regs.rsp - 64#64).toNat - (24#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 64#64).toNat - (24#64).toNat + 16 at inside
    rw [BitVec.toNat_sub_of_le (by simpa using (show 64 ≤ s.regs.rsp.toNat by have := entry.stackRoom; omega))] at inside
    rw [BitVec.toNat_sub_of_le entry.stackRoom]
    simp only [BitVec.toNat_ofNat] at *
    have := entry.stackRoom
    omega

end Discv5.ShellClock.X86_64.Linux
