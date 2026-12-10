import Proofs.Discv5ShellClockX86_64MacosCall
import Models.Discv5ShellClockX86_64MacosSpec
import Equal.Discv5ShellNowX86_64MacOS

namespace Discv5.ShellClock.X86_64.Macos

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
open Discv5.Bucket.X86_64 (spillAddress spills writeN_outside read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 4064
set_option maxHeartbeats 2000000

def callMemory (s : Cpu) : Mem :=
  (spills s 6).writeSize .q (spillAddress s 8) (s.rip + 27#64)

theorem child_mem {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) :
    (childEntry s).mem = callMemory s := by
  change (initialized s).mem.writeSize .q ((initialized s).regs.rsp - 8#64) (s.rip + 27#64) = _
  rw [(prepared_facts entry).2.2.2.2.2.2.2.2.1,
      (prepared_facts entry).2.2.2.2.2.2.2.2.2.2.2, Discv5.Bucket.X86_64.spill_one_less]
  rfl

theorem child_memory_outside {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s)
    {a : Val} (outside : ¬(frame s.regs.rsp).Contains a) :
    (childEntry s).mem.read a = s.mem.read a := by
  rw [child_mem entry]
  unfold callMemory Mem.writeSize
  rw [writeN_outside, spills_outside entry 6 (by decide) outside]
  intro i hi eq
  exact outside (eq ▸ slot_inside entry (n := 8) (by decide) (by decide) hi)

theorem child_continuation {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) :
    Discv5.ShellNow.X86_64.MacOS.continuation (childEntry s) = s.rip + 27#64 := by
  unfold Discv5.ShellNow.X86_64.MacOS.continuation
  rw [child_mem entry, child_stack entry]
  exact read_write_word _ _ _

theorem child_loaded {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) :
    ∀ i < Discv5.ShellNow.X86_64.MacOS.image.length,
      (childEntry s).mem.read ((childEntry s).rip + BitVec.ofNat 64 i) =
        Discv5.ShellNow.X86_64.MacOS.image[i]!.toBitVec := by
  intro i hi
  rw [child_pc, child_memory_outside entry]
  · exact entry.child i hi
  · intro inside
    have code := region_offset _ (entry.valid (childText s.rip) (by simp)) i hi
    exact (entry.stable _ (by simp) _ (by simp)) _ code inside


theorem child_stack_exact {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) : (childEntry s).regs.rsp = s.regs.rsp - 64#64 := by
  rw [child_stack entry]
  rfl

theorem child_frame_eq {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) :
    Discv5.ShellNow.X86_64.MacOS.frame (childEntry s).regs.rsp = childFrame s.regs.rsp := by
  rw [child_stack_exact entry]
  simp only [Discv5.ShellNow.X86_64.MacOS.frame, childFrame]
  rw [BitVec.sub_sub]
  rfl

theorem child_slot_in_frame {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) {a : Val}
    (h : (Discv5.ShellNow.X86_64.MacOS.returnSlot (childEntry s).regs.rsp).Contains a) :
    (frame s.regs.rsp).Contains a := by
  rw [child_stack_exact entry] at h
  simp only [Region.Contains, Discv5.ShellNow.X86_64.MacOS.returnSlot] at h
  change (s.regs.rsp - 64#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 64#64).toNat + 8 at h
  change (s.regs.rsp - 64#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 64#64).toNat + 64
  omega

theorem child_slot_value {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) :
    (childEntry s).mem.readSize .q (Discv5.ShellNow.X86_64.MacOS.importSlot (childEntry s).rip).base = clockAPI := by
  rw [child_pc, ← entry.clockValue]
  change (childEntry s).mem.readN (clockSlot s.rip).base 8 = s.mem.readN (clockSlot s.rip).base 8
  apply Discv5.ENREndpoint.X86_64.readN_congr
  intro i hi
  apply child_memory_outside entry
  intro stack
  have valid : (clockSlot s.rip).Valid := entry.valid _ (by simp)
  have slot := region_offset _ valid i hi
  exact (entry.stable _ (by simp) _ (by simp)) _ slot stack

theorem child_entry {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) :
    Discv5.ShellNow.X86_64.MacOS.Entry g clockAPI (childEntry s) := by
  have stackNat : (childEntry s).regs.rsp.toNat = s.regs.rsp.toNat - 64 := by
    rw [child_stack_exact entry]
    apply BitVec.toNat_sub_of_le
    change 64 ≤ s.regs.rsp.toNat
    have := entry.stackRoom
    omega
  have childValid : (childFrame s.regs.rsp).Valid := entry.valid _ (by simp)
  have frameValid : (frame s.regs.rsp).Valid := entry.valid _ (by simp)
  have resumeInside : (text s.rip).Contains (s.rip + 27#64) := by
    exact slot_in_text entry 10
  refine {
    loaded := child_loaded entry
    live := ?_
    stackAligned := ?_
    stackLower := ?_
    codeValid := ?_
    slotValid := ?_
    frameValid := ?_
    returnValid := ?_
    slotValue := child_slot_value entry
    frameSeparate := ?_
    codeGrant := ?_
    readGrant := ?_
    writeGrant := ?_
    apiExecutable := entry.clockExecutable
    resumeSP := ?_
    resume := ?_
    apiOutside := ?_
    returnOutside := ?_ }
  · change (initialized s).ms = none
    exact (prepared_facts entry).2.2.1
  · rw [stackNat]; have := entry.stackAligned; have := entry.stackRoom; omega
  · rw [stackNat]; have := entry.stackRoom; omega
  · rw [child_pc]; exact entry.valid (childText s.rip) (by simp)
  · rw [child_pc]; exact entry.valid (clockSlot s.rip) (by simp)
  · rw [child_frame_eq entry]; exact childValid
  · rw [child_stack_exact entry]
    change (s.regs.rsp - 64#64).toNat + 8 ≤ 2 ^ 64
    change (s.regs.rsp - 64#64).toNat + 64 ≤ 2 ^ 64 at frameValid
    omega
  · intro a child
    have inside : (childFrame s.regs.rsp).Contains a := (child_frame_eq entry) ▸ child
    refine ⟨?_, ?_, ?_⟩
    · rw [child_pc]; change ¬ (childText s.rip).Contains a
      intro h; exact (entry.stable _ (by simp) (childText s.rip) (by simp)) a h inside
    · rw [child_pc]; change ¬ (clockSlot s.rip).Contains a
      intro h; exact (entry.stable _ (by simp) (clockSlot s.rip) (by simp)) a h inside
    · intro slot; exact entry.frameChildApart a (child_slot_in_frame entry slot) inside
  · intro a code; rw [child_pc] at code
    exact entry.codeGrant a (Or.inr (Or.inl code))
  · intro a h
    rcases h with child | slot | imp
    · exact entry.readGrant a (Or.inr (Or.inl ((child_frame_eq entry) ▸ child)))
    · exact entry.readGrant a (Or.inl (child_slot_in_frame entry slot))
    · rw [child_pc] at imp
      exact entry.readGrant a (Or.inr (Or.inr (Or.inr (Or.inl imp))))
  · intro a child
    exact entry.writeGrant a (Or.inr (Or.inl ((child_frame_eq entry) ▸ child)))
  · rw [child_stack_exact entry]
    change canonical (s.regs.rsp - 64#64 + 8#64) = true
    have h : s.regs.rsp - 64#64 + 8#64 = s.regs.rsp - 56#64 := by bv_decide
    rw [h]
    have inside := slot_inside entry (n := 7) (by decide) (by decide) (j := 0) (by decide)
    simpa [spillAddress] using (entry.readGrant _ (Or.inl inside)).2
  · rw [child_continuation entry]
    exact ⟨(entry.codeGrant _ (Or.inl resumeInside)).2, (entry.codeGrant _ (Or.inl resumeInside)).1⟩
  · rw [child_pc, child_continuation entry]
    exact ⟨entry.apiOutside _ (by simp) (childText s.rip) (by simp), Ne.symm entry.childReturnNotAPI⟩
  · rw [child_pc, child_continuation entry]
    exact fun h => entry.callerChildApart _ resumeInside h

/-- The registered theorem is applied to the actual nested entry and the
same synchronous clock reply; the resulting execution and trace are unique. -/
theorem child_checked {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (clock : Discv5.ShellNow.X86_64.MacOS.Completion)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements) :
    ∃ t events, Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) t events ∧
      events.length ≤ 9 ∧
      (∀ other trace, Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) other trace →
        other = t ∧ trace = events) ∧
      ∀ mid steps, Discv5.ShellNow.X86_64.MacOS.Replay clockAPI
        (Discv5.ShellNow.X86_64.MacOS.continuation (childEntry s)) clock (childEntry s) steps mid → steps.length ≤ 9 := by
  exact checked.termination g clockAPI clock (childEntry s) (child_entry entry)

theorem child_reference {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {events : List Discv5.ShellNow.X86_64.MacOS.Observation}
    (entry : Entry g clockAPI rngAPI s) (clock : Discv5.ShellNow.X86_64.MacOS.Completion)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    (finished : Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) t events) :
    t.regs.rax = clockResult clock := by
  simpa [clockResult] using
    checked.reference g clockAPI clock (childEntry s) t events (child_entry entry) finished

/-- Concrete preservation needed by the continuation, independently of the
child theorem's abstract reference result. -/
theorem child_preserved {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {events : List Discv5.ShellNow.X86_64.MacOS.Observation}
    (entry : Entry g clockAPI rngAPI s) (clock : Discv5.ShellNow.X86_64.MacOS.Completion)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    (finished : Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) t events) :
    t.ms = none ∧ t.rip = s.rip + 27#64 ∧ t.regs.rsp = s.regs.rsp - 56#64 ∧
    t.regs.rbx = output s ∧ t.regs.rbp = 8#64 ∧ t.regs.rax = clockResult clock ∧
    ∀ a, ¬(childFrame s.regs.rsp).Contains a → ¬(frame s.regs.rsp).Contains a →
      t.mem.read a = s.mem.read a := by
  have preserved := checked.abi g clockAPI clock (childEntry s) t events (child_entry entry) finished
  have framed := (checked.memorySafety g clockAPI clock (childEntry s) t events (child_entry entry) finished).2
  have rb := preserved.2.2.2.1 .rbx (by simp)
  have rp := preserved.2.2.2.1 .rbp (by simp)
  have initialRB : (childEntry s).regs.rbx = output s := (prepared_facts entry).2.2.2.2.2.2.2.2.2.1
  have initialRP : (childEntry s).regs.rbp = 8#64 := (prepared_facts entry).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨preserved.1, ?_, ?_, ?_, ?_, child_reference entry clock checked finished, ?_⟩
  · rw [preserved.2.1, child_continuation entry]
  · rw [preserved.2.2.1, child_stack_exact entry]
    bv_decide
  · simpa [Regs.get, initialRB] using rb
  · simpa [Regs.get, initialRP] using rp
  · intro a outsideChild outsideFrame
    rw [framed a, child_memory_outside entry outsideFrame]
    simpa [child_frame_eq entry] using outsideChild

end Discv5.ShellClock.X86_64.Macos
