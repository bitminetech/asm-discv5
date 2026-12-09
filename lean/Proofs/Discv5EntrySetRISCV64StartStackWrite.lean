import Proofs.Discv5EntrySetRISCV64ScanLoopNoWrite

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement word_regs view)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false
def StackWrites (s : Machine) (trace : List Access) : Prop := ∀ e ∈ trace, FailureWrite s e

theorem stackWrites_append {s : Machine} {a b : List Access}
    (left : StackWrites s a) (right : StackWrites s b) : StackWrites s (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with ha | hb
  · exact left e ha
  · exact right e hb

theorem stackWrites_one (s : Machine) {e : Access} (none : e.write = none) : StackWrites s [e] := by
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  intro a n hit
  rw [none] at hit
  contradiction

theorem noWrites_stack (s : Machine) {trace : List Access} (none : NoWrites trace) : StackWrites s trace := by
  intro e member a n hit
  rw [none e member] at hit
  contradiction

private theorem stackwrite_pushed_input (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState,Discv5.Bucket.RISCV64.pushState,read_put_other _ _ _ _ pc,
      word_regs,read_put_other _ _ _ _ next]
    exact ih

theorem stackwrite_setup_arguments {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace.length = 19 ∧ StackWrites s trace ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨trace,start,len,writes⟩ := spills_failure_write entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide),Discv5.Bucket.RISCV64.push_pc p s base 13,
      Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (stateAddress s) :=
    (stackwrite_pushed_input p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.stateReg
  have reg11 : u.regs.get? .x11 = some (keyLoan s).base :=
    (stackwrite_pushed_input p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.keyReg
  have reg12 : u.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan s).size) :=
    (stackwrite_pushed_input p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.keyLengthReg
  have reg13 : u.regs.get? .x13 = some (valueLoan s).base :=
    (stackwrite_pushed_input p s base 13 .x13 (by decide) (by decide) (by decide)).trans entry.valueReg
  have reg14 : u.regs.get? .x14 = some (BitVec.ofNat 64 (valueLoan s).size) :=
    (stackwrite_pushed_input p s base 13 .x14 (by decide) (by decide) (by decide)).trans entry.valueLengthReg
  obtain ⟨a,ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x9 .x10 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using reg10) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x18 .x11 (keyLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg11) rfl rfl
  obtain ⟨d,cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x19 .x12 (BitVec.ofNat 64 (keyLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg12) rfl rfl
  obtain ⟨e,ce⟩ := cd.moveAt (j := (18 : SiteIndex)) entry .x20 .x13 (valueLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg13) rfl rfl
  obtain ⟨f,cf⟩ := ce.moveAt (j := (19 : SiteIndex)) entry .x21 .x14 (BitVec.ofNat 64 (valueLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg14) rfl rfl
  refine ⟨_,_,((((start.append a).append b).append d).append e).append f,by simpa [List.length_append,len],by refine (stackWrites_append (stackWrites_append (stackWrites_append (stackWrites_append (stackWrites_append writes ?_) ?_) ?_) ?_) ?_) <;> apply stackWrites_one <;> rfl,cf,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  all_goals try exact Discv5.Bucket.RISCV64.push_mem p s base 13
  intro a readable away
  exact push_preserves_readable entry readable away 13 (by decide)
private theorem stackwrite_mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem stackwrite_scan_start {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace.length = 21 ∧ StackWrites s trace ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x23 = some (mappedBytes (view p s) (countAddress s) 8) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨trace, u, start, len, writes, c, r9, r18, r19, r20, r21, memory, preserved⟩ := stackwrite_setup_arguments entry
  have span (i : Nat) (fit : i < 8) : Readable s (countAddress s + BitVec.ofNat 64 i) :=
    ⟨table s, by simp [readRegions], count_inside entry i fit⟩
  have aligned : (stateAddress s + (496 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [countAddress,countOffset] using count_aligned entry
  have val : mappedBytes (view p u) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
    apply stackwrite_mappedBytes_congr_at
    intro i fit
    apply preserved _ (span i fit)
    intro inStack
    exact entry.stackApart (table s) (by simp) _ inStack (count_inside entry i fit)
  obtain ⟨a, ca⟩ := c.loadAt (j := (20 : SiteIndex)) entry .x9 .x23 (stateAddress s) 496
    (by simpa [prepared,Gpr.read,read_put_other] using r9)
    (by simpa [countAddress,countOffset] using span) aligned rfl rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (21 : SiteIndex)) entry .x22 .zero 0 0 rfl rfl rfl
  refine ⟨_,_,(start.append a).append b,by simpa [List.length_append,len],by refine (stackWrites_append (stackWrites_append writes ?_) ?_) <;> apply stackWrites_one <;> rfl,cb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,val,countAddress,countOffset,r9,r18,r19,r20,r21]
  all_goals try simpa [countAddress,countOffset] using val
  all_goals try exact memory
  intro addr readable away
  exact preserved addr readable away
theorem stackwrite_initial_head {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace.length = 21 ∧ StackWrites s trace ∧ ScanHead p s base 0 t := by
  obtain ⟨trace,t,run,len,writes,cursor,state,key,keySize,value,valueSize,index,length,memory,unchanged⟩ := stackwrite_scan_start entry
  exact ⟨trace,t,run,len,writes,cursor,Nat.zero_le _,index,length,state,key,keySize,value,valueSize,memory,unchanged⟩


theorem stackwrite_scan_from_entry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace.length ≤ 2902 ∧ StackWrites s trace ∧
      ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key)
        (scan (input p s).key (oldEntries p s)).2 t := by
  obtain ⟨start,u,run,lenStart,writesStart,head⟩ := stackwrite_initial_head entry
  obtain ⟨rest,t,follow,lenRest,writesRest,exit⟩ := nowrite_scan_loop entry head (count p s) (by omega)
  simp only [List.drop_zero,Nat.zero_add] at exit
  rw [scan_index] at exit
  have cap := entry.countBound
  simp [capacity] at cap
  exact ⟨_,t,run.append follow,by simp only [List.length_append]; omega,stackWrites_append writesStart (noWrites_stack s writesRest),exit⟩

end Discv5.EntrySet.RISCV64
