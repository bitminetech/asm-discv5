import Proofs.Discv5SessionPutX86_64ParentPC
namespace Discv5.Copy.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem put_contains_offset (r : Region) (valid : r.Valid) {i : Nat} (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]
  omega

theorem put_canonical_trace {g : Grants} {s t : Cpu} {trace : List Observation}
    (entry : Entry g s) (completed : Completed s t trace) :
    trace = callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat := by
  have sites : ∀ offset ∈ offsets, offset < Image.x86_64.length := by decide +kernel
  have witness : Completed s (afterCall s) (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) := by
    refine ⟨replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn ?_ ?_ ?_ ?_, rfl⟩
    · intro offset member equal
      change continuation s = (code s).base + BitVec.ofNat 64 offset at equal
      exact entry.externalReturn (equal ▸ put_contains_offset (code s) entry.codeValid (sites offset member))
    · intro i hi j hj equal
      exact entry.separateCode _ (put_contains_offset (code s) entry.codeValid hj)
        (equal.symm ▸ put_contains_offset (destination s) entry.destinationValid hi)
    · intro i hi j hj equal
      exact entry.separateStack _ (put_contains_offset (stack s) entry.stackValid hj)
        (equal.symm ▸ put_contains_offset (destination s) entry.destinationValid hi)
    · intro i hi j hj equal
      exact entry.separate _ (put_contains_offset (source s) entry.sourceValid hj)
        (equal.symm ▸ put_contains_offset (destination s) entry.destinationValid hi)
  exact (completed.1.unique witness.1 completed.2 witness.2).2
end Discv5.Copy.X86_64
namespace Discv5.SessionPut.X86_64
set_option linter.unusedSimpArgs false
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem copy_trace_window {g : Discv5.Copy.X86_64.Grants} {s t : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} {high low : Address}
    (entry : Discv5.Copy.X86_64.Entry g s) (completed : Discv5.Copy.X86_64.Completed s t trace)
    (stack : s.regs.rsp = low) (apart : high ≠ low) :
    ∀ e ∈ trace.map copyObservation, StackWindowEvent high low e := by
  rw [Discv5.Copy.X86_64.put_canonical_trace entry completed]
  intro e member
  simp only [Discv5.Copy.X86_64.callTrace, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | copy) | (rfl | rfl | rfl)
  all_goals try simp [StackWindowEvent, copyObservation, stack, apart, Ne.symm apart]
  simp only [Discv5.Copy.X86_64.copyTrace, List.mem_map, List.mem_range] at copy
  obtain ⟨o, ⟨i, hi, rfl⟩, rfl⟩ := copy
  simp [StackWindowEvent, copyObservation]

theorem copy_site_safe (base : Address) (i : Nat) (member : i ∈ ([0, 3, 5, 8] : List Nat)) :
    ParentSafePC base ⟨copyTarget base + BitVec.ofNat 64 i, 0, none, none⟩ := by
  have certificate : ∀ i ∈ ([0, 3, 5, 8] : List Nat),
      (-6960#64 + BitVec.ofNat 64 i) ≠ (BitVec.ofNat 64 offsets[6]!) ∧
      (-6960#64 + BitVec.ofNat 64 i) ≠ (BitVec.ofNat 64 offsets[51]!) ∧
      (-6960#64 + BitVec.ofNat 64 i) ≠ (-128#64 + BitVec.ofNat 64 Discv5.SessionFind.X86_64.offsets[6]!) ∧
      (-6960#64 + BitVec.ofNat 64 i) ≠ (-128#64 + BitVec.ofNat 64 Discv5.SessionFind.X86_64.offsets[33]!) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := certificate i member
  simp only [ParentSafePC, sitePC, Discv5.SessionFind.X86_64.sitePC, findTarget, copyTarget]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro eq
  all_goals try simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
  all_goals rw [BitVec.add_comm base _, BitVec.add_comm base _] at eq
  all_goals have e := (BitVec.add_left_inj base).mp eq
  · exact a e
  · exact b e
  · exact c e
  · exact d e

theorem copy_trace_pc {g : Discv5.Copy.X86_64.Grants} {s t : Cpu}
    {trace : List Discv5.Copy.X86_64.Observation} {base : Address}
    (entry : Discv5.Copy.X86_64.Entry g s) (completed : Discv5.Copy.X86_64.Completed s t trace)
    (here : s.rip = copyTarget base) :
    ∀ e ∈ trace.map copyObservation, ParentSafePC base e := by
  rw [Discv5.Copy.X86_64.put_canonical_trace entry completed]
  intro e member
  simp only [Discv5.Copy.X86_64.callTrace, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | copy) | (rfl | rfl | rfl)
  · simpa [ParentSafePC, copyObservation, here] using copy_site_safe base 0 (by decide)
  · simp only [Discv5.Copy.X86_64.copyTrace, List.mem_map, List.mem_range] at copy
    obtain ⟨o, ⟨i, hi, rfl⟩, rfl⟩ := copy
    simpa [ParentSafePC, copyObservation, here] using copy_site_safe base 3 (by decide)
  · simpa [ParentSafePC, copyObservation, here] using copy_site_safe base 3 (by decide)
  · simpa [ParentSafePC, copyObservation, here] using copy_site_safe base 5 (by decide)
  · simpa [ParentSafePC, copyObservation, here] using copy_site_safe base 8 (by decide)
end Discv5.SessionPut.X86_64
