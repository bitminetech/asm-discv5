import ImportedProofs.Discv5SendWhoareyouX86_64.Finish

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Discv5.Reseed.X86_64 (wrapperAccesses)

set_option maxRecDepth 16384

theorem scalar_operands (instructions : List Instr) (s : Cpu) :
    (scalarEvents instructions s).flatMap (fun e => e.2.2) = operandTrace instructions s := by
  induction instructions generalizing s with
  | nil => rfl
  | cons op rest ih => simp [scalarEvents, operandTrace, ih]

theorem ScalarPlan.event_site {base : Val} {sites : List (Nat × Instr)}
    {s : Cpu} {events : List Event} (plan : ScalarPlan base sites s events)
    (e : Event) (member : e ∈ events) :
    ∃ off, (off, e.2.1) ∈ sites ∧ e.1 = base + BitVec.ofNat 64 off := by
  induction plan with
  | nil => simp at member
  | @next off op tail cpu accesses events pc _ _ _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, pc⟩
    · obtain ⟨off, here, addr⟩ := ih later
      exact ⟨off, List.mem_cons_of_mem _ here, addr⟩

theorem Fragment.fetch_bytes (fragment : Fragment) {base : Val} {edges : CallWords} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 fragment.sites.head!) (live : s.ms = none)
    (e : Event) (there : e ∈ scalarEvents fragment.instructions s) :
    ∀ p, DataByte ⟨false, e.1, e.2.1.len⟩ p → ∃ k < extent, p = base + BitVec.ofNat 64 k := by
  obtain ⟨events, plan⟩ := fragment.scalar_plan base s pc live
  have ops : ((fragment.sites.zip fragment.instructions).map Prod.snd) = fragment.instructions := by
    cases fragment <;> rfl
  have traces := plan.events
  rw [ops] at traces
  rw [← traces] at there
  obtain ⟨off, here, addr⟩ := plan.event_site e there
  have fit := (fragment.listed edges _ here).2.2
  rintro p ⟨i, hi, rfl⟩
  change i < e.2.1.len at hi
  change off + e.2.1.len ≤ extent at fit
  refine ⟨off + i, by omega, ?_⟩
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Fragment.access (fragment : Fragment) {base : Val} {edges : CallWords} {s : Cpu}
    {scope : BorrowScope} (pc : s.rip = base + BitVec.ofNat 64 fragment.sites.head!)
    (live : s.ms = none)
    (code : ∀ k < extent, scope.shared (base + BitVec.ofNat 64 k))
    (read : ∀ access ∈ operandTrace fragment.instructions s, access.write = false →
      ∀ p, DataByte access p → scope.protected p)
    (write : ∀ access ∈ operandTrace fragment.instructions s, access.write = true →
      ∀ p, DataByte access p → scope.exclusive p) :
    ∀ e ∈ scalarEvents fragment.instructions s,
      CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  intro e there
  have inFragment (access : DataAccess) (present : access ∈ e.2.2) :
      access ∈ operandTrace fragment.instructions s := by
    rw [← scalar_operands]
    exact List.mem_flatMap.mpr ⟨e, there, present⟩
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (instruction | ⟨access, present, load, byte⟩)
    · obtain ⟨k, hi, rfl⟩ := fragment.fetch_bytes (edges := edges) pc live e there p instruction
      exact .inl (code k hi)
    · exact read access (inFragment access present) load p byte
  · rintro p ⟨access, present, store, byte⟩
    exact write access (inFragment access present) store p byte

private theorem word_inside {region : Region} {off : Nat} {w : Bool} {p : Val}
    (valid : region.Valid) (fits : off + 8 ≤ region.bytes)
    (byte : DataByte ⟨w, region.base + BitVec.ofNat 64 off, 8⟩ p) : region.Contains p := by
  obtain ⟨i, hi, rfl⟩ := byte
  have present := caller_region_contains_offset region valid (off + i) (by
    change i < 8 at hi
    omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at present
  exact present

theorem header_accesses {s : Cpu} (live : s.ms = none) (stack : StackLoan s)
    (scratch : (scratchRegion s).Valid) (access : DataAccess)
    (present : access ∈ operandTrace Fragment.header.instructions s) :
    access.write = true ∧ ∀ p, DataByte access p →
      (privateStack s).Contains p ∨ (scratchRegion s).Contains p := by
  rw [header_operands s live] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1480) (private_stack_valid stack)
      (by change 1480 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1472) (private_stack_valid stack)
      (by change 1472 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1464) (private_stack_valid stack)
      (by change 1464 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1456) (private_stack_valid stack)
      (by change 1456 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1448) (private_stack_valid stack)
      (by change 1448 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := true) (off := 1440) (private_stack_valid stack)
      (by change 1440 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11032) scratch
      (by change 11032 + 8 ≤ 65536; decide) byte)⟩
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11016) scratch
      (by change 11016 + 8 ≤ 65536; decide) byte)⟩
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11024) scratch
      (by change 11024 + 8 ≤ 65536; decide) byte)⟩
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11112) scratch
      (by change 11112 + 8 ≤ 65536; decide) byte)⟩
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11096) scratch
      (by change 11096 + 8 ≤ 65536; decide) byte)⟩
  · exact ⟨rfl, fun _ byte => .inr (word_inside (off := 11104) scratch
      (by change 11104 + 8 ≤ 65536; decide) byte)⟩

theorem iv_accesses {s original : Cpu} (live : s.ms = none) (ctx : s.regs.r15 = original.regs.rdi)
    (scratch : (scratchRegion original).Valid) (access : DataAccess)
    (present : access ∈ operandTrace Fragment.iv.instructions s) :
    access.write = true ∧ ∀ p, DataByte access p → (scratchRegion original).Contains p := by
  rw [iv_operands s live, ctx] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact ⟨rfl, fun _ byte => word_inside (off := 6792) scratch
      (by change 6792 + 8 ≤ 65536; decide) byte⟩
  · exact ⟨rfl, fun _ byte => word_inside (off := 6776) scratch
      (by change 6776 + 8 ≤ 65536; decide) byte⟩
  · exact ⟨rfl, fun _ byte => word_inside (off := 6784) scratch
      (by change 6784 + 8 ≤ 65536; decide) byte⟩

theorem return_valid {s : Cpu} (stack : StackLoan s) : (returnRegion s).Valid := stack.upper

theorem leave_accesses {s original : Cpu} (live : s.ms = none)
    (sp : s.regs.rsp = original.regs.rsp - 56#64) (stack : StackLoan original)
    (access : DataAccess) (present : access ∈ operandTrace Fragment.leave.instructions s) :
    access.write = false ∧ ∀ p, DataByte access p →
      (privateStack original).Contains p ∨ (returnRegion original).Contains p := by
  rw [leave_operands s live, sp] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1440) (private_stack_valid stack)
      (by change 1440 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1448) (private_stack_valid stack)
      (by change 1448 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1456) (private_stack_valid stack)
      (by change 1456 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1464) (private_stack_valid stack)
      (by change 1464 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1472) (private_stack_valid stack)
      (by change 1472 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte
  · refine ⟨rfl, fun p byte => .inl (word_inside (w := false) (off := 1480) (private_stack_valid stack)
      (by change 1480 + 8 ≤ 1488; decide) ?_)⟩
    simpa [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using byte

  · refine ⟨rfl, fun p byte => .inr (word_inside (w := false) (off := 0) (return_valid stack)
      (by change 0 + 8 ≤ 8; decide) ?_)⟩
    simpa [returnRegion, BitVec.sub_add_cancel] using byte

end Discv5.SendWhoareyou.X86_64
