import Proofs.Discv5EntrySetRISCV64RouteCount
import Proofs.Discv5EntrySetRISCV64Invoke
import Proofs.Discv5EntrySetRISCV64Geometry
import Proofs.Discv5EntrySetRISCV64Readback
import Proofs.Discv5EntrySetRISCV64Return
import Proofs.Discv5EntrySetRISCV64Full
import Proofs.Discv5EntrySetRISCV64Native

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem counted_success_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {same : Bool}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i same s) (fit : i < 16) (within : i ≤ count p initial)
    (space : same = false → count p initial < capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 11602 ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ j < 13, savedGpr t j = savedGpr initial j) := by
  have execute {u : Machine} (ready : UpdateRegisters p initial base i u) :
      ∃ trace t, Replay base (link initial) u trace t ∧ trace.length ≤ 600 ∧ Frame p initial t ∧
        t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 0 ∧
        t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ j < 13, savedGpr t j = savedGpr initial j) := by
    obtain ⟨trace,stored,mid,copied,t,run,frame,pc,result,stack,saved,_⟩ := update_success entry checked ready fit
    have keyBound := entry.keySize.2
    have valBound := entry.valueSize
    simp [keyCapacity] at keyBound
    simp [valueCapacity] at valBound
    exact ⟨trace,t,run,by omega,frame,pc,result,stack,saved⟩
  cases same with
  | true =>
    obtain ⟨trace,t,run,len,frame,pc,result,sp,saved⟩ := execute (replacement_ready exit)
    exact ⟨trace,t,run,by omega,frame,pc,result,sp,saved⟩
  | false =>
    have available := space rfl
    have route : ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 11000 ∧ ShiftEnd p initial base i t := by
      by_cases last : i = count p initial
      · obtain ⟨trace,t,run,len,ready,_⟩ := counted_append_from_exit entry exit available last
        exact ⟨trace,t,run,by omega,ready⟩
      · obtain ⟨trace,t,run,len,ready,_⟩ := counted_shift_from_exit entry checked exit available (by omega)
        exact ⟨trace,t,run,by omega,ready⟩
    obtain ⟨a,u,run,lenA,at58⟩ := route
    obtain ⟨b,v,increment,ready,_,lenB⟩ := count_ready entry at58
    obtain ⟨c,t,tail,lenC,frame,pc,result,stack,saved⟩ := execute ready
    exact ⟨_,t,(run.append increment).append tail,by simp only [List.length_append]; omega,frame,pc,result,stack,saved⟩

theorem counted_full_path {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 18 ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some 1 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧
      (∀ a, (table initial).Contains a → (view p t).byteAt a = (view p initial).byteAt a) := by
  obtain ⟨beforeTrace,u,run,lenBefore,c,memory,preserved⟩ := counted_full_decision entry exit full
  obtain ⟨ret,cr⟩ := c.addAt (j := (77 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  let ready := writeAdvance base 76 u .x10 1 (sitePC base 77)
  have atPC : ready.regs.get? .PC = some (base + 224#64) := by simpa [sitePC,siteAt,sites] using cr.pc
  have intact : SpillIntact p initial ready := by
    intro a _
    exact congrArg (fun mem => mem[(p.physical a).toNat]?) memory
  obtain ⟨tail,t,finish,frame,pc,result,sp,saved,mem,tailLength⟩ :=
    exit_entry_set_count entry cr.frame atPC cr.stack intact
  refine ⟨_,t,(run.append ret).append finish,by simp [List.length_append,lenBefore,tailLength],frame,pc,?_,sp,saved,?_⟩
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



theorem completed_bounded {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ trace t, Completed base s t trace ∧ trace.length ≤ 14504 := by
  obtain ⟨first,u,run,lenFirst,exit⟩ := counted_scan_from_entry entry
  by_cases same : (scan (input p s).key (oldEntries p s)).2 = true
  · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
      have h := chosen_found same
      have bound := entry.countBound
      simp [capacity] at bound
      omega
    obtain ⟨last,t,tail,lenLast,_,pc,_,_,_⟩ :=
      counted_success_from_exit entry checked exit fit (chosen_bound p s) (by simp [same])
    exact ⟨_,t,⟨run.append tail,pc⟩,by simp only [List.length_append]; omega⟩
  · have missing : (scan (input p s).key (oldEntries p s)).2 = false := by
      cases h : (scan (input p s).key (oldEntries p s)).2 <;> simp_all
    by_cases room : count p s < capacity
    · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
        have h := chosen_bound p s
        simp [capacity] at room
        omega
      obtain ⟨last,t,tail,lenLast,_,pc,_,_,_⟩ :=
        counted_success_from_exit entry checked exit fit (chosen_bound p s) (by intro _; exact room)
      exact ⟨_,t,⟨run.append tail,pc⟩,by simp only [List.length_append]; omega⟩
    · have full : count p s = capacity := by have h := entry.countBound; omega
      rw [missing] at exit
      obtain ⟨last,t,tail,lenLast,_,pc,_,_,_,_⟩ := counted_full_path entry exit full
      exact ⟨_,t,⟨run.append tail,pc⟩,by simp only [List.length_append]; omega⟩

/-- Every actual native prefix extends to a return within the uniform bound. -/
theorem native_bounded {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ n t, n ≤ 14504 ∧ NativeRun (link s) s n t ∧ t.regs.get? .PC = some (link s) ∧
      (∀ m u, NativeRun (link s) s m u → ∃ k, NativeRun (link s) u k t ∧ m+k=n) ∧
      (∀ m u, NativeRun (link s) s m u → m < n → ∃ v, NativeStep u v) := by
  obtain ⟨trace,t,done,bound⟩ := completed_bounded entry checked
  have run := completed_native entry done
  exact ⟨trace.length,t,bound,run,done.2,fun _ _ pfx => run.extension pfx done.2,
    fun _ _ pfx shorter => run.progress pfx done.2 shorter⟩

end Discv5.EntrySet.RISCV64
