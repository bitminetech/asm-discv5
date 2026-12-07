import Proofs.Discv5WakeupX86_64Boundary

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress spills read_word_unchanged writeN_outside)

def timerState (s : Cpu) : Region := ⟨statePointer s, 233136 + 32*152⟩
def timerDescriptor (s : Cpu) : Region := ⟨stateField s.regs.rdi, 8⟩
def nestedStack (s : Cpu) : Region := Discv5.Action.X86_64.stack (actionBoundary s)
def outputLoan (s : Cpu) : Region := Discv5.Action.X86_64.loan (actionBoundary s)
def wrapperRead (s : Cpu) (a : Address) : Prop :=
  (callerCode s).Contains a ∨ (returnSlot s).Contains a ∨ (stack s).Contains a

structure Entry (g : Grants) (extent : Nat) (s : Cpu) : Prop where
  frame : FrameEntry s
  action : Discv5.Action.X86_64.Entry g extent (actionBoundary s)
  codeBelow : 10784 ≤ s.rip.toNat
  execCode : ∀ addr, (callerCode s).Contains addr → g.executable addr ∧ canonical addr = true
  privateStack : ∀ addr, (stack s).Contains addr → g.readable addr ∧ g.writable addr ∧ canonical addr = true
  readIncoming : ∀ addr, (returnSlot s).Contains addr → g.readable addr ∧ canonical addr = true
  resumeSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnExec : g.executable (continuation s)
  returnOutsideNested : ¬ (Discv5.Action.X86_64.callerCode (actionBoundary s)).Contains (continuation s) ∧
    ¬ (Discv5.Action.X86_64.childCode (actionBoundary s)).Contains (continuation s)
  descriptorValid : (timerDescriptor s).Valid
  timerStateValid : (timerState s).Valid
  readTimers : ∀ addr, (timerDescriptor s).Contains addr ∨ (timerState s).Contains addr → g.readable addr ∧ canonical addr = true
  timersOutside : ∀ addr, (timerDescriptor s).Contains addr ∨ (timerState s).Contains addr → ¬ (stack s).Contains addr
  actionScratchOutside : ∀ i < 8, ¬ (stack s).Contains (Discv5.Action.X86_64.scratchField s + BitVec.ofNat 64 i)
  writableApart : ∀ addr, wrapperRead s addr → ¬ (nestedStack s).Contains addr ∧ ¬ (outputLoan s).Contains addr

theorem call_bytes_outside {s : Cpu} (entry : FrameEntry s) {addr : Address}
    (apart : ¬ (stack s).Contains addr) : (actionBoundary s).mem.read addr = s.mem.read addr := by
  change ((spills s 6).writeSize .q (spillAddress s 8) (actionResume s.rip)).read addr = _
  unfold Mem.writeSize
  rw [writeN_outside, spill_outside entry 6 (by decide) apart]
  intro i inside eq
  exact apart (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i inside)

theorem projected_state {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    statePointer (withGap s) = statePointer s := by
  change (spills s 6).readSize .q (stateField s.regs.rdi) = _
  apply read_word_unchanged
  intro i inside
  exact spill_outside entry.frame 6 (by decide)
    (entry.timersOutside _ (.inl (Discv5.Bucket.X86_64.offset_in entry.descriptorValid inside)))

theorem projected_timer_fields {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    pingTime (withGap s) = pingTime s ∧ refreshTime (withGap s) = refreshTime s := by
  have word (offset : Nat) (within : offset + 8 ≤ (timerState s).size) :
      (spills s 6).readSize .q (statePointer s + BitVec.ofNat 64 offset) =
        s.mem.readSize .q (statePointer s + BitVec.ofNat 64 offset) := by
    apply read_word_unchanged
    intro i inside
    apply spill_outside entry.frame 6 (by decide)
    apply entry.timersOutside
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in entry.timerStateValid (by omega)
  constructor
  · unfold pingTime
    rw [projected_state entry]
    exact word 160 (by change 168 ≤ 238000; decide)
  · unfold refreshTime
    rw [projected_state entry]
    exact word 168 (by change 176 ≤ 238000; decide)

theorem projected_requests {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) {i n : Nat}
    (fits : i+n ≤ 32) :
    requestsAt (withGap s).mem (statePointer s + BitVec.ofNat 64 (233136 + 152*i)) n =
      requestsAt s.mem (statePointer s + BitVec.ofNat 64 (233136 + 152*i)) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let address := statePointer s + BitVec.ofNat 64 (233136 + 152*i)
    have original (off : Nat) (inside : off < 152) :
        (withGap s).mem.read (address + BitVec.ofNat 64 off) =
          s.mem.read (address + BitVec.ofNat 64 off) := by
      apply spill_outside entry.frame 6 (by decide)
      apply entry.timersOutside
      apply Or.inr
      unfold address
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply Discv5.Bucket.X86_64.offset_in entry.timerStateValid
      change 233136 + 152*i + off < 233136 + 32*152
      omega
    have record : requestAt (withGap s).mem address = requestAt s.mem address := by
      have flag : (withGap s).mem.read (address+124) = s.mem.read (address+124) := original 124 (by decide)
      have time : (withGap s).mem.readSize .q (address+128) = s.mem.readSize .q (address+128) := by
        apply read_word_unchanged
        intro j hj
        change (withGap s).mem.read (address + BitVec.ofNat 64 128 + BitVec.ofNat 64 j) =
          s.mem.read (address + BitVec.ofNat 64 128 + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact original (128+j) (by omega)
      unfold requestAt
      rw [flag, time]
    have next : address + 152#64 = statePointer s + BitVec.ofNat 64 (233136 + 152*(i+1)) := by
      unfold address
      rw [show 152#64 = BitVec.ofNat 64 152 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    change (requestAt (withGap s).mem address :: requestsAt (withGap s).mem (address + 152#64) n) =
      (requestAt s.mem address :: requestsAt s.mem (address + 152#64) n)
    rw [record, next, ih (i:=i+1) (by omega)]

theorem projected_deadline {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    expectedDeadline (withGap s) = expectedDeadline s := by
  obtain ⟨ping, refresh⟩ := projected_timer_fields entry
  unfold expectedDeadline requests requestBase
  rw [ping, refresh, projected_state entry]
  exact congrArg (earliest (pingTime s) (refreshTime s)) (projected_requests entry (i:=0) (n:=32) (by decide))

end Discv5.Wakeup.X86_64
