import Proofs.Discv5EntrySetRISCV64TraceCode

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
set_option linter.unusedSimpArgs false

theorem reference_result {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) : Result p s t := by
  obtain ⟨result,_,_,_⟩ := byte_result_universal entry checked done
  have countCorrect := reference_count result
  have entriesCorrect := logical_entries entry result
  have bytes := result.2.2
  have shape : (update (oldEntries p s) (input p s)).1 =
      decideUpdate (oldEntries p s) (input p s).key := by
    cases h : decideUpdate (oldEntries p s) (input p s).key <;> simp [update,h]
  cases h : update (oldEntries p s) (input p s) with
  | mk outcome updated =>
    simp only [h,Prod.fst] at shape
    simp only [h,Prod.snd] at countCorrect entriesCorrect
    change t.regs.get? .x10 = some (returnCode (decideUpdate (oldEntries p s) (input p s).key)) ∧ _ at result
    simp only [Result,h]
    refine ⟨?_,countCorrect,congrArg (List.map Discv5.EntrySet.Entry.enrPair) entriesCorrect,?_⟩
    · simpa [shape] using result.1
    · rw [shape]
      simpa [capacity,slotSize] using bytes

theorem abi_effects {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) :
    (t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      ∀ i < 13, savedGpr t i = savedGpr s i) ∧
    Kept s t ∧ RAMFrame p.ordinary s t ∧ OutsideWrites p s t := by
  obtain ⟨_,frame,sp,saved⟩ := byte_result_universal entry checked done
  refine ⟨⟨done.2,sp,saved⟩,frame.stable.1,frame.stable.2,?_⟩
  intro phys outside
  apply frame.outside phys
  rintro ⟨a,writable,equal⟩
  exact outside ⟨a,writable,equal.symm⟩

theorem termination {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 14504 ∧ NativeRun (link s) s trace.length t ∧
      (∀ n u, NativeRun (link s) s n u → ∃ k, NativeRun (link s) u k t ∧ n+k=trace.length) ∧
      (∀ n u, NativeRun (link s) s n u → n < trace.length → ∃ v, NativeStep u v) ∧
      (∀ u other, Completed base s u other → u = t ∧ other = trace) := by
  obtain ⟨trace,t,done,bound⟩ := completed_bounded entry checked
  have native := completed_native entry done
  refine ⟨t,trace,done,bound,native,fun _ _ pfx => native.extension pfx done.2,
    fun _ _ pfx shorter => native.progress pfx done.2 shorter,?_⟩
  intro u other completed
  obtain ⟨sameTrace,sameState⟩ := replay_trace_unique entry completed.1 completed.2 done.1 done.2
  exact ⟨sameState,sameTrace⟩

theorem immutable_inputs {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) :
    ∀ a, (keyLoan s).Contains a ∨ (valueLoan s).Contains a →
      (view p t).byteAt a = (view p s).byteAt a := by
  obtain ⟨_,frame,_,_⟩ := byte_result_universal entry checked done
  intro a loan
  have readable : Readable s a := by
    rcases loan with key | value
    · exact ⟨keyLoan s,by simp [readRegions],key⟩
    · exact ⟨valueLoan s,by simp [readRegions],value⟩
  have noOwn : ¬OwnsPhysical p s (p.physical a) := by
    rintro ⟨b,writable,equal⟩
    obtain ⟨region,member,inside⟩ := writable
    have ne : b ≠ a := by
      intro same
      subst b
      simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with stackEq | tableEq
      · subst region
        rcases loan with key | value
        · exact entry.stackApart (keyLoan s) (by simp) a inside key
        · exact entry.stackApart (valueLoan s) (by simp) a inside value
      · subst region
        rcases loan with key | value
        · exact entry.tableApart (keyLoan s) (by simp) a inside key
        · exact entry.tableApart (valueLoan s) (by simp) a inside value
    exact entry.platform.backingSeparate b a ne ⟨region,member,inside⟩ (Or.inl readable) equal.symm
  have unchanged := frame.outside (p.physical a) noOwn
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) unchanged

end Discv5.EntrySet.RISCV64
