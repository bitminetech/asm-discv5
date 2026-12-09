import Proofs.Discv5EntrySetRISCV64Effects
import Proofs.Discv5EntrySetRISCV64ReturnNoWrite

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem nowrite_full_decision {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ Cursor p initial base 76 t ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  let n := mappedBytes (view p initial) (countAddress initial) 8
  have nNat : n.toNat = 16 := by simpa [n,count,capacity] using full
  by_cases last : index = count p initial
  · have c : Cursor p initial base 42 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 104
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons]; exact ⟨⟨rfl,by simp⟩,rfl,by simp⟩,cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged
  · have c : Cursor p initial base 45 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (46 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 96
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons]; exact ⟨⟨rfl,by simp⟩,rfl,by simp⟩,cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged

theorem nowrite_full_path {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 18 ∧ NoWrites trace ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 1 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧
      (∀ a, (table initial).Contains a → (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨beforeTrace,u,run,lenBefore,writeBefore,c,memory,preserved⟩ := nowrite_full_decision entry exit full
  obtain ⟨ret,cr⟩ := c.addAt (j := (77 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  let ready := writeAdvance base 76 u .x10 1 (sitePC base 77)
  have atPC : ready.regs.get? .PC = some (base + 224#64) := by simpa [sitePC,siteAt,sites] using cr.pc
  have intact : SpillIntact p initial ready := by
    intro a _
    exact congrArg (fun mem => mem[(p.physical a).toNat]?) memory
  obtain ⟨tail,t,finish,frame,pc,result,sp,saved,mem,tailLength,writeTail⟩ :=
    exit_entry_set_nowrite entry cr.frame atPC cr.stack intact
  refine ⟨_,t,(run.append ret).append finish,by simp [List.length_append,lenBefore,tailLength],by
    intro e member
    rcases List.mem_append.mp member with left | tail
    · rcases List.mem_append.mp left with first | ret
      · exact writeBefore e first
      · simp only [List.mem_singleton] at ret
        subst e
        rfl
    · exact writeTail e tail,frame,pc,?_,sp,saved,?_⟩
  · simpa [ready,prepared,writeAdvance,Gpr.write,read_put_other,read_put] using result
  · intro a inside
    have readable : Readable initial a := ⟨table initial,by simp [readRegions],inside⟩
    have away : ¬(stack initial).Contains a := by
      intro hit
      exact entry.stackApart (table initial) (by simp) a hit inside
    have old := preserved a readable away
    change (t.mem[(p.physical a).toNat]?).getD 0 = _
    rw [mem]
    exact old




theorem failure_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (full : count p s = capacity)
    (missing : (scan (input p s).key (oldEntries p s)).2 = false) :
    ∃ trace t, Completed base s t trace ∧ StackWrites s trace ∧
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨first,u,run,_,writes,exit⟩ := stackwrite_scan_from_entry entry
  rw [missing] at exit
  obtain ⟨last,t,tail,_,none,_,pc,_,_,_,unchanged⟩ := nowrite_full_path entry exit full
  exact ⟨_,t,⟨run.append tail,pc⟩,stackWrites_append writes (noWrites_stack s none),unchanged⟩

theorem failure_writes {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) (failed : t.regs.get? .x10 = some 1) :
    (∀ a, (table s).Contains a → (view p t).byteAt a = (view p s).byteAt a) ∧
      ∀ e ∈ trace, FailureWrite s e := by
  have result := (byte_result_universal entry checked done).1.1
  have outcome : decideUpdate (oldEntries p s) (input p s).key = .full := by
    cases h : decideUpdate (oldEntries p s) (input p s).key <;> simp [h,returnCode] at result
    all_goals try { rw [result] at failed; contradiction }
    rfl
  have shape := outcome_native p s
  rw [outcome] at shape
  have missing : matched p s = false := by
    by_cases same : matched p s = true
    · simp [same] at shape
    · cases h : matched p s with
      | false => rfl
      | true => exact False.elim (same h)
  have full : count p s = capacity := by
    rw [missing] at shape
    simp only [Bool.false_eq_true,if_false] at shape
    by_cases room : count p s < capacity
    · simp [room] at shape
    · have bound := entry.countBound
      omega
  obtain ⟨witness,u,witnessDone,writes,unchanged⟩ := failure_witness entry full missing
  obtain ⟨sameTrace,sameState⟩ := replay_trace_unique entry done.1 done.2 witnessDone.1 witnessDone.2
  cases sameState
  cases sameTrace
  exact ⟨unchanged,writes⟩

theorem failure_write_granted {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) (failed : t.regs.get? .x10 = some 1) :
    ∀ e ∈ trace, ∀ a n, e.write = some (a,n) → ∀ i < n,
      Writable s (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i) ∧
        p.ordinary (p.physical (a + BitVec.ofNat 64 i)) := by
  intro e member a n hit i fit
  have stackHit := (failure_writes entry checked done failed).2 e member a n hit i fit
  have writable : Writable s (a + BitVec.ofNat 64 i) := ⟨stack s,by simp [writeRegions],stackHit⟩
  exact ⟨writable,entry.platform.writeGrant _ writable⟩

end Discv5.EntrySet.RISCV64
