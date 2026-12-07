import Proofs.Discv5WakeupARM64Public

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC group_span slice_write)
open Discv5.Bucket.ARM64 (Access pushed setupTrace)

def Granted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧ Span (callerCode s) e.pc 4 ∧
  (∀ a w, e.read = some (a,w) → s.mem.canRead a w = true ∧
    (Span (stack s) a w ∨ Span (timerDescriptor s) a w ∨ Span (timerState s) a w)) ∧
  (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧
    (Span (stack s) a w ∨ Span (outputLoan s) a w))

theorem grant {actual : Nat} {s : State} (entry : Entry actual s) (i : Site)
    (read write : Option (Address × Nat))
    (reads : ∀ a w, read = some (a,w) → s.mem.canRead a w = true ∧
      (Span (stack s) a w ∨ Span (timerDescriptor s) a w ∨ Span (timerState s) a w))
    (writes : ∀ a w, write = some (a,w) → s.mem.canWrite a w = true ∧
      (Span (stack s) a w ∨ Span (outputLoan s) a w)) :
    Granted s ⟨sitePC s.pc i, read, write⟩ := by
  refine ⟨(entry.frame.callerImage i).2.1, ?_, reads, writes⟩
  exact group_span entry.frame.codeValid (by change 4 * i.val + 4 ≤ 164; have := i.isLt; omega)

theorem grant_plain {actual : Nat} {s : State} (entry : Entry actual s) (i : Site) :
    Granted s (plain s.pc i) := grant entry i none none (by simp) (by simp)

private theorem plain_list {actual : Nat} {s : State} (entry : Entry actual s) (sites : List Nat)
    (fits : ∀ i ∈ sites, i < 41) :
    ∀ e ∈ sites.map (plain s.pc), Granted s e := by
  intro e used
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp used
  exact grant_plain entry ⟨i, fits i member⟩

private theorem grant_stack_write {actual : Nat} {s : State} (entry : Entry actual s)
    (i : Site) (offset : Nat) (fit : offset + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc i, none, some ((stack s).base + BitVec.ofNat 64 offset, 16)⟩ := by
  apply grant entry i none _ (by simp)
  rintro _ _ ⟨⟩
  exact ⟨slice_write s.mem (stack s).base 96 offset 16 entry.frame.stackWrite fit,
    .inl (group_span (stack_valid entry.frame) fit)⟩

private theorem saves_granted {actual : Nat} {s : State} (entry : Entry actual s) (n : Nat) (fit : n ≤ 5) :
    ∀ e ∈ Discv5.Bucket.ARM64.saveTrace s n, Granted s e := by
  induction n with
  | zero => simp [Discv5.Bucket.ARM64.saveTrace]
  | succ n ih =>
    intro e member
    simp only [Discv5.Bucket.ARM64.saveTrace, List.mem_append, List.mem_singleton] at member
    rcases member with head | rfl
    · exact ih (by omega) e head
    · exact grant_stack_write entry ⟨n+2, by omega⟩ (16 * (n+1)) (by omega)

theorem setup_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ setupTrace s, Granted s e := by
  intro e member
  simp only [setupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | rest
  · simpa only [sitePC, show BitVec.ofNat 64 (4 * (0 : Site).val) = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant_stack_write entry 0 0 (by decide)
  · exact grant_plain entry 1
  · exact saves_granted entry 5 (by decide) e rest

theorem initial_reads_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ initialReadTrace s.pc (s.readReg64 .x0) (statePointer s) (refreshTime s), Granted s e := by
  intro e member
  unfold initialReadTrace at member
  rw [List.mem_append] at member
  rcases member with first | rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl
    · exact grant_plain entry 7
    · apply grant entry 8 _ none ?_ (by simp)
      rintro _ _ ⟨⟩
      exact ⟨entry.reads.stateReadable, .inr (.inl (by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          (group_span entry.timerDescriptorValid (offset := 0) (width := 8) (by change 0 + 8 ≤ 8; decide))))⟩
    · apply grant entry 9 _ none ?_ (by simp)
      rintro _ _ ⟨⟩
      exact ⟨entry.reads.pingReadable, .inr (.inr (group_span entry.timerStateValid (offset := 160) (by change 160 + 8 ≤ 233136 + 32 * 152; decide)))⟩
    · apply grant entry 10 _ none ?_ (by simp)
      rintro _ _ ⟨⟩
      exact ⟨entry.reads.refreshReadable, .inr (.inr (group_span entry.timerStateValid (offset := 168) (by change 168 + 8 ≤ 233136 + 32 * 152; decide)))⟩
    · exact grant_plain entry 11
  · split at rest
    · simp at rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl
      · exact grant_plain entry 12
      · exact grant_plain entry 13

private theorem slots_granted {actual : Nat} {s : State} (entry : Entry actual s) (index n : Nat)
    (fits : index + n ≤ 32)
    (reads : ScanReadable s.mem (statePointer s + BitVec.ofNat 64 (233136 + 152*index)) n) :
    ∀ e ∈ scanTrace s.pc (statePointer s + BitVec.ofNat 64 (233136 + 152*index)) s.mem n, Granted s e := by
  induction n generalizing index with
  | zero => simp [scanTrace]
  | succ n ih =>
    intro e member
    let address := statePointer s + BitVec.ofNat 64 (233136 + 152*index)
    rw [scanTrace, List.mem_append] at member
    rcases member with first | rest
    · simp only [slotTrace, List.mem_append] at first
      rcases first with (front | active) | advance
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
        rcases front with rfl | rfl
        · apply grant entry 20 _ none ?_ (by simp)
          rintro _ _ ⟨⟩
          refine ⟨reads.1,.inr (.inr ?_)⟩
          change Span (timerState s) (address + BitVec.ofNat 64 124) 1
          unfold address
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact group_span entry.timerStateValid (by change 233136 + 152*index + 124 + 1 ≤ _; unfold timerState; dsimp only; omega)
        · exact grant_plain entry 21
      · split at active
        · rename_i activeSlot
          have live : (requestAt s.mem address).state ≠ 0#8 := of_decide_eq_true activeSlot
          simp only [activeSlotTrace, List.mem_cons, List.not_mem_nil, or_false] at active
          rcases active with rfl | rfl | rfl
          · apply grant entry 22 _ none ?_ (by simp)
            rintro _ _ ⟨⟩
            refine ⟨reads.2.1 live,.inr (.inr ?_)⟩
            change Span (timerState s) (address + BitVec.ofNat 64 128) 8
            unfold address
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact group_span entry.timerStateValid (by change 233136 + 152*index + 128 + 8 ≤ _; unfold timerState; dsimp only; omega)
          · exact grant_plain entry 23
          · exact grant_plain entry 24
        · simp at active
      · simp only [advanceSlotTrace, List.mem_cons, List.not_mem_nil, or_false] at advance
        rcases advance with rfl | rfl | rfl
        · exact grant_plain entry 25
        · exact grant_plain entry 26
        · exact grant_plain entry 27
    · have next : address + 152#64 = statePointer s + BitVec.ofNat 64 (233136 + 152*(index+1)) := by
        unfold address
        rw [BitVec.add_assoc, show 152#64 = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add]
        congr 2
      exact ih (index+1) (by omega) (next ▸ reads.2.2) e (next ▸ rest)

theorem before_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ preCallTrace s, Granted s e := by
  obtain ⟨_, pointer, _, refresh, _⟩ := read_projection entry.frame entry.reads
  intro e member
  unfold preCallTrace beforeActionTrace at member
  rw [pointer, refresh, pushed_memory] at member
  simp only [List.mem_append] at member
  rcases member with prologue | (((initial | setup) | scan) | invoke)
  · exact setup_granted entry e prologue
  · exact initial_reads_granted entry e initial
  · exact plain_list entry _ (by intro n h; simp at h; omega) e setup
  · rw [← pushed_memory] at scan
    have sameTrace : scanTrace s.pc (statePointer s + requestOffset) (pushed s 6).mem 32 =
        scanTrace s.pc (statePointer s + requestOffset) s.mem 32 := by
      rw [scan_from_flags, scan_from_flags, (spilled_slots entry.frame 32 _
        entry.reads.requestsOutside entry.reads.requestReadable).2]
    rw [sameTrace] at scan
    exact slots_granted entry 0 32 (by decide) entry.reads.requestReadable e scan
  · exact plain_list entry _ (by intro n h; simp at h; omega) e invoke

end Discv5.Wakeup.ARM64
