import Proofs.Discv5WakeupX86_64Public

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress spill_one_less offset_in)

def ReadZone (s : Cpu) (p : Address) : Prop :=
  (stack s).Contains p ∨ (returnSlot s).Contains p ∨ (timerDescriptor s).Contains p ∨ (timerState s).Contains p

def WriteZone (s : Cpu) (p : Address) : Prop := (stack s).Contains p ∨ (outputLoan s).Contains p

def BodyGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ReadZone s p ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    WriteZone s p ∧ g.writable p ∧ canonical p = true

theorem read_zone_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    {p : Address} (inside : ReadZone s p) : g.readable p ∧ canonical p = true := by
  rcases inside with stack | ret | desc | state
  · have allow := entry.privateStack _ stack
    exact ⟨allow.1, allow.2.2⟩
  · exact entry.readIncoming _ ret
  · exact entry.readTimers _ (.inl desc)
  · exact entry.readTimers _ (.inr state)

theorem write_zone_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    {p : Address} (inside : WriteZone s p) : g.writable p ∧ canonical p = true := by
  rcases inside with stack | loan
  · exact (entry.privateStack _ stack).2
  · exact (entry.action.actionGrant _ loan).2

theorem body_grant {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (e : Access)
    (exec : Span (callerCode s) e.pc e.width)
    (read : ∀ a w, e.read = some (a,w) → ∀ i < w, ReadZone s (a + BitVec.ofNat 64 i))
    (write : ∀ a w, e.write = some (a,w) → ∀ i < w, WriteZone s (a + BitVec.ofNat 64 i)) :
    BodyGranted g s e :=
  ⟨fun i hi => ⟨exec i hi, entry.execCode _ (exec i hi)⟩,
    fun a w eq i hi => ⟨read a w eq i hi, read_zone_granted entry (read a w eq i hi)⟩,
    fun a w eq i hi => ⟨write a w eq i hi, write_zone_granted entry (write a w eq i hi)⟩⟩

theorem site_span {s : Cpu} (entry : FrameEntry s) (i : Site) :
    Span (callerCode s) (sitePC s.rip i) (instructions[i.val]!.len) := by
  have fit := (by decide +kernel :
    ∀ j : Site, offsets[j.val]! + instructions[j.val]!.len ≤ 133) i
  exact group_span entry.codeValid fit

theorem plain_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    BodyGranted g s (plain s.rip i) :=
  body_grant entry _ (site_span entry.frame i) (fun _ _ impossible => nomatch impossible)
    (fun _ _ impossible => nomatch impossible)

theorem reading_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site)
    (p : Address) (w : Nat) (reads : ∀ j < w, ReadZone s (p + BitVec.ofNat 64 j)) :
    BodyGranted g s (reading s.rip i p w) := by
  refine body_grant entry (reading s.rip i p w) (site_span entry.frame i) ?_ (fun _ _ impossible => nomatch impossible)
  intro a w' eq j hj
  have same : (p,w) = (a,w') := Option.some.inj eq
  cases same
  exact reads j hj

theorem writing_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site)
    (p : Address) (w : Nat) (writes : ∀ j < w, WriteZone s (p + BitVec.ofNat 64 j)) :
    BodyGranted g s (writing s.rip i p w) := by
  refine body_grant entry (writing s.rip i p w) (site_span entry.frame i) (fun _ _ impossible => nomatch impossible) ?_
  intro a w' eq j hj
  have same : (p,w) = (a,w') := Option.some.inj eq
  cases same
  exact writes j hj

theorem stack_save_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (n : Nat)
    (fits : n ≤ 6) : ∀ event ∈ spillTrace s n, BodyGranted g s event := by
  induction n with
  | zero => simp [spillTrace]
  | succ n ih =>
    intro event occurs
    rcases List.mem_append.mp occurs with prior | last
    · exact ih (by omega) event prior
    · have eq : event = spillEvent s n := List.mem_singleton.mp last
      subst event
      let i : Site := ⟨n, by omega⟩
      have index : instructions[i.val]!.len = if n < 2 then 1 else 2 := by
        dsimp only [i]
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 => rfl
        | _+6 => omega
      change BodyGranted g s ⟨sitePC s.rip i, (if n < 2 then 1 else 2), none, some (spillAddress s (n+1), 8)⟩
      rw [← index]
      exact writing_granted entry i _ _ (fun j hj => .inl (spill_span entry.frame (by omega) (by omega) j hj))

theorem stack_pop_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (n : Nat)
    (fits : n ≤ 6) : ∀ event ∈ popTrace s n, BodyGranted g s event := by
  induction n with
  | zero => simp [popTrace]
  | succ n ih =>
    intro event occurs
    rcases List.mem_append.mp occurs with prior | last
    · exact ih (by omega) event prior
    · have eq : event = popEvent s n := List.mem_singleton.mp last
      subst event
      let i : Site := ⟨33+n, by omega⟩
      have index : instructions[i.val]!.len = if n < 4 then 2 else 1 := by
        dsimp only [i]
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 => rfl
        | _+6 => omega
      change BodyGranted g s ⟨sitePC s.rip i, (if n < 4 then 2 else 1), some (spillAddress s (6-n), 8), none⟩
      rw [← index]
      exact reading_granted entry i _ _ (fun j hj => .inl (spill_span entry.frame (by omega) (by omega) j hj))

theorem timer_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) (p : Address) (w : Nat) (allowed : Span (timerState s) p w) :
    BodyGranted g s (reading s.rip i p w) :=
  reading_granted entry i p w (fun j hj => .inr (.inr (.inr (allowed j hj))))

theorem slot_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (index : Nat) (fits : index < 32) (flag : BitVec 8) :
    ∀ event ∈ slotTrace s.rip (statePointer s + BitVec.ofNat 64 (233136 + 152*index)) flag,
      BodyGranted g s event := by
  let p := statePointer s + BitVec.ofNat 64 (233136 + 152*index)
  have marker : BodyGranted g s (reading s.rip 17 (p+124) 1) := by
    apply timer_granted entry
    change Span (timerState s) (statePointer s + BitVec.ofNat 64 (233136 + 152*index) + BitVec.ofNat 64 124) 1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact group_span entry.timerStateValid (by change 233136 + 152*index + 124 + 1 ≤ 233136+32*152; omega)
  have deadline : BodyGranted g s (reading s.rip 19 (p+128) 8) := by
    apply timer_granted entry
    change Span (timerState s) (statePointer s + BitVec.ofNat 64 (233136 + 152*index) + BitVec.ofNat 64 128) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact group_span entry.timerStateValid (by change 233136 + 152*index + 128 + 8 ≤ 233136+32*152; omega)
  intro event member
  change event ∈ slotTrace s.rip p flag at member
  unfold slotTrace at member
  by_cases zero : flag = 0#8
  · simp only [if_pos zero, takeTrace, advanceTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
    rcases member with h | h | h | h | h <;> subst event
    · exact marker
    · exact plain_granted entry 18
    · exact plain_granted entry 22
    · exact plain_granted entry 23
    · exact plain_granted entry 24
  · simp only [if_neg zero, takeTrace, advanceTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
    rcases member with h | h | h | h | h | h | h | h <;> subst event
    · exact marker
    · exact plain_granted entry 18
    · exact deadline
    · exact plain_granted entry 20
    · exact plain_granted entry 21
    · exact plain_granted entry 22
    · exact plain_granted entry 23
    · exact plain_granted entry 24

theorem scan_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (mem : Mem)
    (index n : Nat) (fits : index+n ≤ 32) :
    ∀ event ∈ scanTrace s.rip (statePointer s + BitVec.ofNat 64 (233136 + 152*index)) mem n,
      BodyGranted g s event := by
  induction n generalizing index with
  | zero => simp [scanTrace]
  | succ n ih =>
    intro event member
    rcases List.mem_append.mp member with head | tail
    · exact slot_granted entry index (by omega) _ event head
    · have next : statePointer s + BitVec.ofNat 64 (233136+152*index) + 152 =
          statePointer s + BitVec.ofNat 64 (233136+152*(index+1)) := by
        change statePointer s + BitVec.ofNat 64 (233136+152*index) + BitVec.ofNat 64 152 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      rw [next] at tail
      exact ih (index+1) (by omega) event tail

theorem initial_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ∀ event ∈ initialTrace s.rip (withGap s), BodyGranted g s event := by
  have desc : BodyGranted g s (reading s.rip 8 (stateField (withGap s).regs.rdi) 8) :=
    reading_granted entry 8 _ 8 (fun i hi => .inr (.inr (.inl (offset_in entry.descriptorValid hi))))
  have ping : BodyGranted g s (reading s.rip 9 (statePointer (withGap s)+160) 8) := by
    apply timer_granted entry
    rw [projected_state entry]
    change Span (timerState s) (statePointer s + BitVec.ofNat 64 160) 8
    exact group_span entry.timerStateValid (by change 168 ≤ 238000; decide)
  have refresh : BodyGranted g s (reading s.rip 10 (statePointer (withGap s)+168) 8) := by
    apply timer_granted entry
    rw [projected_state entry]
    change Span (timerState s) (statePointer s + BitVec.ofNat 64 168) 8
    exact group_span entry.timerStateValid (by change 176 ≤ 238000; decide)
  intro event member
  unfold initialTrace at member
  rcases List.mem_append.mp member with common | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at common
    rcases common with h | h | h | h | h | h <;> subst event
    · exact plain_granted entry 7
    · exact desc
    · exact ping
    · exact refresh
    · exact plain_granted entry 11
    · exact plain_granted entry 12
  · split at tail
    · simp at tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with h | h <;> subst event
      · exact plain_granted entry 13
      · exact plain_granted entry 14

theorem before_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ∀ event ∈ preCallTrace s, BodyGranted g s event := by
  intro event member
  unfold preCallTrace beforeActionTrace at member
  simp only [List.mem_append, or_assoc] at member
  rcases member with spill | gap | initial | setup | scan | invoke
  · exact stack_save_granted entry 6 (by decide) event spill
  · have eq : event = plain s.rip 6 := List.mem_singleton.mp gap
    subst event
    exact plain_granted entry 6
  · exact initial_granted entry event initial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with h | h <;> subst event
    · exact plain_granted entry 15
    · exact plain_granted entry 16
  · unfold requestBase at scan
    rw [projected_state entry] at scan
    exact scan_granted entry (withGap s).mem 0 32 (by decide) event scan
  · unfold invokeTrace at invoke
    simp only [List.mem_cons, List.not_mem_nil, or_false] at invoke
    rcases invoke with h | h | h | h <;> subst event
    · exact plain_granted entry 25
    · exact plain_granted entry 26
    · exact plain_granted entry 27
    · have addr : (withGap s).regs.rsp - 8#64 = spillAddress s 8 := Discv5.Bucket.X86_64.spill_one_less s 7
      rw [addr]
      exact writing_granted entry 28 _ 8 (fun i hi => .inl (spill_span entry.frame (by decide) (by decide) i hi))

theorem after_granted {g : Grants} {extent : Nat} {s t : Cpu} {events : Transcript}
    (entry : Entry g extent s) (run : Run s t events) :
    ∀ event ∈ events.after, BodyGranted g s event := by
  let a := run.callState
  let b := run.actionResult
  have view : ActionView a (actionBoundary s) := run.atCall
  have size : Discv5.Action.X86_64.size a = 24 := view.samePublic.2.2.2.2.2.2.2
  intro event member
  rw [run.last] at member
  rcases List.mem_append.mp member with payload | tail
  · unfold payloadTrace at payload
    change event ∈ [plain s.rip 29, plain s.rip 30] ++
      (if b.regs.rax = 0#64 then [] else [writing s.rip 31 (payloadAddress b) 8]) at payload
    rcases List.mem_append.mp payload with common | optional
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at common
      rcases common with h | h <;> subst event
      · exact plain_granted entry 29
      · exact plain_granted entry 30
    · by_cases empty : b.regs.rax = 0#64
      · simp [empty] at optional
      · simp only [if_neg empty, List.mem_singleton] at optional
        subst event
        apply writing_granted entry
        intro j hj
        exact .inr (view.loan ▸ payload_owned (view.entry entry.action) run.result size empty j hj)
  · unfold returnTrace at tail
    simp only [List.mem_append, List.mem_singleton, or_assoc] at tail
    rcases tail with h | pops | h
    · subst event
      exact plain_granted entry 32
    · exact stack_pop_granted entry 6 (by decide) event pops
    · subst event
      exact reading_granted entry 39 _ 8 (fun i hi => .inr (.inl (offset_in entry.frame.returnValid hi)))

theorem scan_trace_length (base start : Address) (mem : Mem) (n : Nat) :
    (scanTrace base start mem n).length ≤ 8*n := by
  induction n generalizing start with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [scanTrace, List.length_append]
    have fit := ih (start + 152)
    have slot : (slotTrace base start (requestAt mem start).state).length ≤ 8 := by
      unfold slotTrace takeTrace advanceTrace
      split <;> simp
    omega

theorem trace_length {s t : Cpu} {events : Transcript} (run : Run s t events) :
    events.length ≤ 352 := by
  have scan := scan_trace_length s.rip (requestBase (withGap s)) (withGap s).mem 32
  have ini : (initialTrace s.rip (withGap s)).length ≤ 8 := by
    unfold initialTrace
    split <;> simp
  have post : (payloadTrace s.rip run.actionResult).length ≤ 3 := by
    unfold payloadTrace
    split <;> simp
  have nested := run.nestedBound
  unfold Transcript.length Transcript.body
  rw [run.first, run.last]
  simp only [preCallTrace, beforeActionTrace, invokeTrace, List.length_append, List.length_cons, List.length_nil]
  have save : (spillTrace s 6).length = 6 := rfl
  have restore : (returnTrace s).length = 8 := rfl
  omega

end Discv5.Wakeup.X86_64
