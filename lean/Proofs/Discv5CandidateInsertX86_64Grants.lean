import Models.Discv5CandidateInsertX86_64Public
import Proofs.Discv5CandidateInsertX86_64Bound
import Proofs.Discv5ActionX86_64Stack

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Span group_span)
set_option maxRecDepth 4096

theorem caller_code_span {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    Span (callerCode s.rip) (sitePC s.rip i) (instructionAt i).len := by
  have fit : ∀ j : Site, offsets[j.val]! + (instructionAt j).len ≤ image.length := by decide +kernel
  exact group_span (entry.codeValid (callerCode s.rip) (by simp [code])) (fit i)

theorem caller_fetch_granted {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    ∀ n < (instructionAt i).len, let p := sitePC s.rip i + BitVec.ofNat 64 n
      (callerCode s.rip).Contains p ∧ a.exec p ∧ canonical p = true := by
  intro n hn p
  have found := caller_code_span entry i n hn
  exact ⟨found, entry.executable _ (by simp [code]) p found⟩

theorem readable_loan {a : Authority} {s : Cpu} (entry : Entry a s) {p : Address}
    (loan : (contextLoan s).Contains p ∨ (localLoan s).Contains p ∨ (nodeLoan s).Contains p ∨
      (lookupLoan s).Contains p ∨ (stack s).Contains p ∨ (returnSlot s).Contains p) :
    a.read p ∧ canonical p = true := by
  rcases loan with h | h | h | h | h | h
  · exact entry.readable _ (by simp) p h
  · exact entry.readable _ (by simp) p h
  · exact entry.readable _ (by simp) p h
  · exact entry.readable _ (by simp) p h
  · exact entry.readable _ (by simp) p h
  · exact entry.readable _ (by simp) p h

theorem writable_loan {a : Authority} {s : Cpu} (entry : Entry a s) {p : Address}
    (loan : (stack s).Contains p ∨ (tableLoan s).Contains p) :
    a.write p ∧ canonical p = true := by
  refine ⟨entry.writable p loan, ?_⟩
  rcases loan with stk | table
  · exact (entry.readable (stack s) (by simp) p stk).2
  · exact (entry.readable (lookupLoan s) (by simp) p (table_in_lookup entry table)).2

theorem plain_event_granted {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    EventGranted a s (event s.rip i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨inside, exec, canonical⟩ := caller_fetch_granted entry i n hn
    exact ⟨⟨callerCode s.rip, by simp [code], inside⟩, exec, canonical⟩
  · intro p width h; cases h
  · intro p width h; cases h

theorem stack_read_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (i : Site) (p : Address) (span : Span (stack s) p 8) :
    EventGranted a s ⟨sitePC s.rip i, (instructionAt i).len, some (p, 8), none⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (plain_event_granted entry i).1
  · intro q width h; cases h
    intro n hn
    have inside := span n hn
    have auth := readable_loan entry (p := p + BitVec.ofNat 64 n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside)))))
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside)))), auth⟩
  · intro q width h; cases h

theorem stack_write_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (i : Site) (p : Address) (span : Span (stack s) p 8) :
    EventGranted a s ⟨sitePC s.rip i, (instructionAt i).len, none, some (p, 8)⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (plain_event_granted entry i).1
  · intro q width h; cases h
  · intro q width h; cases h
    intro n hn
    have inside := span n hn
    exact ⟨Or.inl inside, writable_loan entry (Or.inl inside)⟩

theorem prologue_event_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n < 6) : EventGranted a s (prologueEvent s n) := by
  let site : Site := ⟨n, by omega⟩
  have length : (instructionAt site).len = if n < 2 then 1 else 2 := by
    have checked : ∀ j : Fin 6, (instructionAt ⟨j.val, Nat.lt_trans j.isLt (by decide : 6 < 73)⟩).len = if j.val < 2 then 1 else 2 := by decide +kernel
    exact checked ⟨n, fit⟩
  have span : Span (stack s) (Discv5.Bucket.X86_64.spillAddress s (n + 1)) 8 := by
    intro j hj
    exact slot_inside entry (by omega) (by omega) hj
  have granted := stack_write_granted entry site _ span
  simpa only [prologueEvent, sitePC, site, length] using granted

theorem prologue_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) : ∀ e ∈ prologueTrace s n, EventGranted a s e := by
  induction n with
  | zero => simp [prologueTrace]
  | succ n ih =>
    intro e member
    simp only [prologueTrace, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact ih (by omega) e earlier
    · exact prologue_event_granted entry n (by omega)

theorem pop_event_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n < 6) : EventGranted a s (popEvent s n) := by
  have length : (instructionAt (popSite n)).len = if n < 4 then 2 else 1 := by
    have checked : ∀ j : Fin 6, (instructionAt (popSite j.val)).len = if j.val < 4 then 2 else 1 := by decide +kernel
    exact checked ⟨n, fit⟩
  have span : Span (stack s) (Discv5.Bucket.X86_64.spillAddress s (6 - n)) 8 := by
    intro j hj
    exact slot_inside entry (by omega) (by omega) hj
  have granted := stack_read_granted entry (popSite n) _ span
  simpa only [popEvent, length] using granted

theorem pop_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (n : Nat) (fit : n ≤ 6) : ∀ e ∈ popTrace s n, EventGranted a s e := by
  induction n with
  | zero => simp [popTrace]
  | succ n ih =>
    intro e member
    simp only [popTrace, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact ih (by omega) e earlier
    · exact pop_event_granted entry n (by omega)

theorem return_read_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    EventGranted a s ⟨sitePC s.rip 72, 1, some (s.regs.rsp, 8), none⟩ := by
  have fetch := caller_fetch_granted entry 72
  have length : (instructionAt 72).len = 1 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have value := fetch n (by simpa only [length] using hn)
    exact ⟨⟨callerCode s.rip, by simp [code], value.1⟩, value.2⟩
  · intro p width h; cases h
    intro n hn
    have inside : (returnSlot s).Contains (s.regs.rsp + BitVec.ofNat 64 n) :=
      Discv5.Bucket.X86_64.offset_in entry.returnValid hn
    have auth := entry.readable (returnSlot s) (by simp) _ inside
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr inside)))), auth⟩
  · intro p width h; cases h

theorem finish_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ finishTrace s, EventGranted a s e := by
  intro e member
  simp only [finishTrace, List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | pop) | rfl
  · exact plain_event_granted entry 65
  · exact pop_trace_granted entry 6 (by decide) e pop
  · exact return_read_granted entry

theorem reject_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ rejectTrace s, EventGranted a s e := by
  intro e member
  simp only [rejectTrace, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | tail
  · exact plain_event_granted entry 64
  · exact finish_trace_granted entry e tail

def FetchGranted (a : Authority) (s : Cpu) (pc : Address) (width : Nat) : Prop :=
  ∀ n < width, (∃ r ∈ code s.rip, r.Contains (pc + BitVec.ofNat 64 n)) ∧
    a.exec (pc + BitVec.ofNat 64 n) ∧ canonical (pc + BitVec.ofNat 64 n) = true

def ByteReadGranted (a : Authority) (s : Cpu) (read : DataRead) : Prop :=
  let (p, width) := readAddress read
  ∀ n < width,
    ((contextLoan s).Contains (p + BitVec.ofNat 64 n) ∨ (localLoan s).Contains (p + BitVec.ofNat 64 n) ∨
     (nodeLoan s).Contains (p + BitVec.ofNat 64 n) ∨ (lookupLoan s).Contains (p + BitVec.ofNat 64 n) ∨
     (stack s).Contains (p + BitVec.ofNat 64 n) ∨ (returnSlot s).Contains (p + BitVec.ofNat 64 n)) ∧
    a.read (p + BitVec.ofNat 64 n) ∧ canonical (p + BitVec.ofNat 64 n) = true

theorem blend_granted {a : Authority} {s : Cpu} {base : Address} (sites : List CalleeSite) (reads : List DataRead)
    (fetches : ∀ i ∈ sites, FetchGranted a s (Discv5.Model.ByteEqual.X86_64.sitePC base i)
      (Discv5.Model.ByteEqual.X86_64.instructionAt i).len)
    (data : ∀ d ∈ reads, ByteReadGranted a s d) :
    ∀ e ∈ blend base sites reads, EventGranted a s e := by
  induction sites generalizing reads with
  | nil => simp [blend]
  | cons site sites ih =>
    have first := fetches site (by simp)
    have rest : ∀ i ∈ sites, FetchGranted a s (Discv5.Model.ByteEqual.X86_64.sitePC base i)
        (Discv5.Model.ByteEqual.X86_64.instructionAt i).len := by
      intro i member
      exact fetches i (by simp [member])
    by_cases readSite : readsAt site
    · cases reads with
      | nil =>
        intro e member
        simp only [blend, readSite, if_true, List.head?_nil, Option.map_none,
          List.tail_nil, List.mem_cons] at member
        rcases member with rfl | tail
        · exact ⟨first, by intros; contradiction, by intros; contradiction⟩
        · exact ih [] rest (by simp) e tail
      | cons r rs =>
        have allowed := data r (by simp)
        have later : ∀ d ∈ rs, ByteReadGranted a s d := by
          intro d member; exact data d (by simp [member])
        intro e member
        simp only [blend, readSite, if_true, List.head?_cons, Option.map_some,
          List.tail_cons, List.mem_cons] at member
        rcases member with rfl | tail
        · refine ⟨first, ?_, by intros; contradiction⟩
          intro p width h
          cases hr : readAddress r with
          | mk addr size =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simpa only [ByteReadGranted, hr] using allowed
        · exact ih rs rest later e tail
    · intro e member
      simp only [blend, readSite, Bool.false_eq_true, if_false, List.mem_cons] at member
      rcases member with rfl | tail
      · exact ⟨first, by intros; contradiction, by intros; contradiction⟩
      · exact ih reads rest data e tail

theorem equal_trace_granted {a : Authority} {initial s t : Cpu} {sites : List CalleeSite}
    (entry : Entry a initial) (ready : EqualCall initial s)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (enteredEqual initial s) t sites) :
    ∀ e ∈ blend (equalPC initial.rip) sites
      (Discv5.Model.ByteEqual.X86_64.dataReads (enteredEqual initial s) sites), EventGranted a initial e := by
  let child := enteredEqual initial s
  have checked := checkedEqualEntry entry ready
  obtain ⟨_, reads, fetches⟩ := (X86_64.discv5_equal.equal.memorySafety a.toAuthority child checked).2 t sites complete
  refine blend_granted sites _ ?_ ?_
  · intro site member n hn
    obtain ⟨inside, exec, canonical⟩ := fetches site member n hn
    have codeHere : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
    have pc : child.rip = equalPC initial.rip := rfl
    rw [pc] at inside exec canonical
    exact ⟨⟨_, codeHere, inside⟩, exec, canonical⟩
  · intro d member
    have granted := reads d member
    cases d with
    | inputByte p =>
      obtain ⟨inLoan, read, canonical⟩ := granted
      change ∀ n < 1, _
      intro n hn
      have zero : n = 0 := by omega
      subst n
      simp only [BitVec.add_zero]
      refine ⟨?_, read, canonical⟩
      rcases inLoan with left | right
      · have region : (Region.mk s.regs.rdi s.regs.rdx.toNat).Contains p := left
        rw [ready.left, ready.length] at region
        exact Or.inr (Or.inl region)
      · have region : (Region.mk s.regs.rsi s.regs.rdx.toNat).Contains p := right
        rw [ready.right, ready.length] at region
        have whole : (nodeLoan initial).Contains p := by
          change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 32 at region
          change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 104
          omega
        exact Or.inr (Or.inr (Or.inl whole))
    | returnWord p =>
      obtain ⟨address, readable⟩ := granted
      change ∀ n < 8, _
      intro n hn
      obtain ⟨inside, read, canonical⟩ := readable n hn
      have stack : child.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 8 := (enter_equal entry ready).2.2.1
      change p = child.regs.rsp at address
      rw [address, stack] at read canonical ⊢
      have within := slot_inside entry (n := 8) (by decide) (by decide) hn
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl within)))), read, canonical⟩

private theorem region_point {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := p.isLt; omega
  have exact : r.base.toNat + i = p.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]

theorem find_trace_granted {a : Authority} {initial s t : Cpu} {trace : List Access}
    (entry : Entry a initial) (ready : FindCall initial s)
    (complete : Discv5.CandidateFind.X86_64.Completed (enteredFind initial s) t trace) :
    ∀ e ∈ trace, EventGranted a initial e := by
  let child := enteredFind initial s
  have checked := checkedFindEntry entry ready
  have grants := (X86_64.discv5_candidate_find.equal.memorySafety a child t trace checked complete).1
  intro e member
  obtain ⟨codeSpan, exec, readable, writable⟩ := grants e member
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have permission := exec n hn
    rcases codeSpan with caller | callee
    · have region : (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
      have inside := caller n hn
      change (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region).Contains _ at inside
      exact ⟨⟨_, region, inside⟩, permission⟩
    · have region : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
      have inside := callee n hn
      change (⟨Discv5.CandidateFind.X86_64.target (findPC initial.rip), Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Contains _ at inside
      rw [find_target] at inside
      exact ⟨⟨_, region, inside⟩, permission⟩
  · intro p width read n hn
    obtain ⟨span, permissions⟩ := readable p width read
    have permit := permissions n hn
    let point := p + BitVec.ofNat 64 n
    refine ⟨?_, permit⟩
    rcases span with stk | ret | table | needle
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (find_stack_inside entry ready (stk n hn))))))
    · have inReturn := ret n hn
      have sp := (enter_find entry ready).2.2.1
      change (Region.mk child.regs.rsp 8).Contains point at inReturn
      rw [sp] at inReturn
      obtain ⟨j, hj, eq⟩ := region_point inReturn
      have inside := slot_inside entry (n := 8) (by decide) (by decide) hj
      rw [eq] at inside
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inside))))
    · have inside := table n hn
      change (Region.mk s.regs.rdi Discv5.Reference.CandidateFind.lookupSize).Contains point at inside
      rw [ready.left] at inside
      exact Or.inr (Or.inr (Or.inr (Or.inl inside)))
    · have inside := needle n hn
      change (Region.mk s.regs.rsi 32).Contains point at inside
      rw [ready.right] at inside
      have whole : (nodeLoan initial).Contains point := by
        change (node initial).toNat ≤ point.toNat ∧ point.toNat < (node initial).toNat + 32 at inside
        change (node initial).toNat ≤ point.toNat ∧ point.toNat < (node initial).toNat + 104
        omega
      exact Or.inr (Or.inr (Or.inl whole))
  · intro p width write n hn
    obtain ⟨span, permissions⟩ := writable p width write
    have inside := find_stack_inside entry ready (span n hn)
    exact ⟨Or.inl inside, permissions n hn⟩

theorem closer_trace_granted {a : Authority} {initial s t : Cpu} {index : Nat}
    {events : List Discv5.Model.Closer.X86_64.Observation}
    (entry : Entry a initial) (inside : index < count initial) (ready : CloserCall initial s index)
    (complete : Discv5.Requirements.Closer.X86_64.Completed (enteredCloser initial s) t events) :
    ∀ e ∈ events.map (closerAccess (closerPC initial.rip)), EventGranted a initial e := by
  let child := enteredCloser initial s
  have checked := checkedCloserEntry entry inside ready
  obtain ⟨reads, fetches⟩ := (X86_64.discv5_closer.equal.memorySafety (closerAuthority a) child checked).2 t events complete
  intro e member
  obtain ⟨event, eventMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨site, pc, fetchGrant⟩ := fetches event eventMember
  have childPC : child.rip = closerPC initial.rip := rfl
  rw [childPC] at pc
  have siteLookup : Discv5.Model.Closer.X86_64.siteAt (event.1 - closerPC initial.rip).toNat = some site := by
    rw [pc]
    exact closer_site_lookup _ _
  have shape : closerAccess (closerPC initial.rip) event =
      ⟨event.1, (Discv5.Model.Closer.X86_64.instructionAt site).len, event.2.map closerReadAddress, none⟩ := by
    unfold closerAccess
    rw [siteLookup]
    rfl
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨inCode, exec, canonical⟩ := fetchGrant n hn
    change (⟨closerPC initial.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region).Contains _ at inCode
    exact ⟨⟨_, by simp [code], inCode⟩, exec, canonical⟩
  · intro p width eq
    cases observation : event.2 with
    | none => simp [observation] at eq
    | some data =>
      have allowed := reads data (List.mem_filterMap.mpr ⟨event, eventMember, observation⟩)
      cases data with
      | inputWord address =>
        simp only [observation, Option.map_some, closerReadAddress, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        obtain ⟨loan, permissions⟩ := allowed
        intro n hn
        have policy := permissions n hn
        let point := address + BitVec.ofNat 64 n
        refine ⟨?_, policy⟩
        rcases loan with left | right | target
        · have inNode := left n hn
          change (Region.mk s.regs.rdi 32).Contains point at inNode
          rw [ready.left] at inNode
          have whole : (nodeLoan initial).Contains point := by
            change (node initial).toNat ≤ point.toNat ∧ point.toNat < (node initial).toNat + 32 at inNode
            change (node initial).toNat ≤ point.toNat ∧ point.toNat < (node initial).toNat + 104
            omega
          exact Or.inr (Or.inr (Or.inl whole))
        · have inSlot := right n hn
          change (Region.mk s.regs.rsi 32).Contains point at inSlot
          rw [ready.right] at inSlot
          exact Or.inr (Or.inr (Or.inr (Or.inl (slot_in_lookup entry inside inSlot))))
        · have inTarget := target n hn
          change (Region.mk s.regs.rdx 32).Contains point at inTarget
          rw [ready.target] at inTarget
          have whole : (lookupLoan initial).Contains point := by
            change (lookup initial).toNat ≤ point.toNat ∧ point.toNat < (lookup initial).toNat + 32 at inTarget
            change (lookup initial).toNat ≤ point.toNat ∧ point.toNat < (lookup initial).toNat + Discv5.Reference.CandidateFind.lookupSize
            unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
              Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
            omega
          exact Or.inr (Or.inr (Or.inr (Or.inl whole)))
      | returnWord address =>
        simp only [observation, Option.map_some, closerReadAddress, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        obtain ⟨addressEq, _, permissions⟩ := allowed
        intro n hn
        have policy := permissions n hn
        have sp := (enter_closer entry ready).2.2.1
        change address = child.regs.rsp at addressEq
        rw [addressEq, sp] at policy ⊢
        have within := slot_inside entry (n := 8) (by decide) (by decide) hn
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl within)))), policy⟩
  · intro p width h; cases h

theorem copy_trace_granted {a : Authority} {initial s t : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    {events : List Discv5.Copy.X86_64.Observation}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) (disp : Address)
    (op : instructionAt site = ⟨.call (.rel disp), 5⟩)
    (target : sitePC initial.rip site + 5#64 + disp = copyPC initial.rip)
    (resume : sitePC initial.rip site + 5#64 = copyResume initial next)
    (sourceLoan : ∀ p, (⟨src, width⟩ : Region).Contains p → (lookupLoan initial).Contains p ∨ (nodeLoan initial).Contains p)
    (complete : Discv5.Copy.X86_64.Completed (enteredCopy initial s next) t events) :
    ∀ e ∈ events.map copyAccess, EventGranted a initial e := by
  let child := enteredCopy initial s next
  have checked := checkedCopyEntry entry args disp op target resume
  have grants := (X86_64.discv5_copy.equal.memorySafety (copyGrants a) child t events checked complete).1
  have size : child.regs.rdx.toNat = width := by
    change s.regs.rdx.toNat = width
    rw [args.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt args.lengthBound]
  have source : child.regs.rsi = src := args.source
  have dest : child.regs.rdi = dst := args.destination
  have sp := (enter_copy entry args disp op target resume).2.2.1
  intro e member
  obtain ⟨event, inEvents, rfl⟩ := List.mem_map.mp member
  obtain ⟨fetch, reads, writes⟩ := grants event inEvents
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨inCode, execute⟩ := fetch n hn
    have region : (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region) ∈ code initial.rip := by simp [code]
    change (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region).Contains _ at inCode
    exact ⟨⟨_, region, inCode⟩, execute, (entry.executable _ region _ inCode).2⟩
  · intro p count eq n hn
    obtain ⟨sourceOrStack, read⟩ := reads p count eq n hn
    let point := p + BitVec.ofNat 64 n
    rcases sourceOrStack with input | stk
    · change (⟨child.regs.rsi, child.regs.rdx.toNat⟩ : Region).Contains point at input
      rw [source, size] at input
      rcases sourceLoan point input with lookup | node
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl lookup))), readable_loan entry (Or.inr (Or.inr (Or.inr (Or.inl lookup))))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl node)), readable_loan entry (Or.inr (Or.inr (Or.inl node)))⟩
    · change (⟨child.regs.rsp, 8⟩ : Region).Contains point at stk
      rw [sp] at stk
      obtain ⟨j, hj, equal⟩ := region_point stk
      have within := slot_inside entry (n := 8) (by decide) (by decide) hj
      rw [equal] at within
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl within)))), readable_loan entry (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl within)))))⟩
  · intro p count eq n hn
    cases observed : event.write with
    | none => simp [copyAccess, observed] at eq
    | some address =>
      simp only [copyAccess, observed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      have zero : n = 0 := by omega
      subst n
      simp only [BitVec.add_zero]
      obtain ⟨output, permission⟩ := writes address observed
      change (⟨child.regs.rdi, child.regs.rdx.toNat⟩ : Region).Contains address at output
      rw [dest, size] at output
      have table := args.destinationTable address output
      exact ⟨Or.inr table, writable_loan entry (Or.inr table)⟩

theorem loan_read_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (i : Site) (p : Address)
    (span : ∀ n < 8, (contextLoan s).Contains (p + BitVec.ofNat 64 n) ∨ (lookupLoan s).Contains (p + BitVec.ofNat 64 n)) :
    EventGranted a s ⟨sitePC s.rip i, (instructionAt i).len, some (p, 8), none⟩ := by
  refine ⟨(plain_event_granted entry i).1, ?_, by intros; contradiction⟩
  intro q width h; cases h
  intro n hn
  rcases span n hn with context | lookup
  · exact ⟨Or.inl context, readable_loan entry (Or.inl context)⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl lookup))), readable_loan entry (Or.inr (Or.inr (Or.inr (Or.inl lookup))))⟩

theorem table_write_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (i : Site) (p : Address) (span : Span (tableLoan s) p 8) :
    EventGranted a s ⟨sitePC s.rip i, (instructionAt i).len, none, some (p, 8)⟩ := by
  refine ⟨(plain_event_granted entry i).1, by intros; contradiction, ?_⟩
  intro q width h; cases h
  intro n hn
  have inside := span n hn
  exact ⟨Or.inr inside, writable_loan entry (Or.inr inside)⟩

theorem plain_traces_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    (∀ e ∈ equalBranchTrace s, EventGranted a s e) ∧
    (∀ e ∈ findSetupTrace s, EventGranted a s e) ∧
    (∀ e ∈ findBranchTrace s, EventGranted a s e) ∧
    (∀ e ∈ scanGuardTrace s, EventGranted a s e) ∧
    (∀ e ∈ closerSetupTrace s, EventGranted a s e) ∧
    (∀ e ∈ closerBranchTrace s, EventGranted a s e) ∧
    (∀ e ∈ scanAdvanceTrace s, EventGranted a s e) ∧
    (∀ e ∈ capacityTrace s, EventGranted a s e) ∧
    (∀ e ∈ shiftSetupTrace s, EventGranted a s e) ∧
    (∀ e ∈ shiftCheckTrace s, EventGranted a s e) ∧
    (∀ e ∈ shiftArgumentsTrace s, EventGranted a s e) ∧
    (∀ e ∈ placeArgumentsTrace s, EventGranted a s e) := by
  simp only [equalBranchTrace, findSetupTrace, findBranchTrace, scanGuardTrace, closerSetupTrace,
    closerBranchTrace, scanAdvanceTrace, capacityTrace, shiftSetupTrace, shiftCheckTrace,
    shiftArgumentsTrace, placeArgumentsTrace]
  split <;> simp [plain_event_granted entry]

theorem prepare_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ prepareTrace s, EventGranted a s e := by
  intro e member
  simp only [prepareTrace, List.mem_append] at member
  rcases member with spills | plain
  · exact prologue_trace_granted entry 6 (by decide) e spills
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at plain
    rcases plain with rfl | rfl | rfl | rfl <;> exact plain_event_granted entry _

theorem count_read_granted {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site) :
    EventGranted a s ⟨sitePC s.rip i, (instructionAt i).len, some (countAddress s, 8), none⟩ := by
  apply loan_read_granted entry
  intro n hn
  exact Or.inr (table_in_lookup entry (count_word_table entry n hn))

theorem scan_start_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ scanStartTrace s, EventGranted a s e := by
  intro e member
  simp only [scanStartTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have granted := count_read_granted entry 22
    exact granted
  · exact plain_event_granted entry 23

theorem count_trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ countTrace s, EventGranted a s e := by
  intro e member
  simp only [countTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact count_read_granted entry 56
  all_goals exact plain_event_granted entry _

theorem equal_setup_granted {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∀ e ∈ equalSetupTrace s, EventGranted a s e := by
  have valid : (contextLoan s).Valid := by
    change (scratch s + 8#64).toNat + 8 ≤ 2^64
    have small : (scratch s).toNat + 8 < 2^64 := by have := entry.contextValid; omega
    rw [BitVec.toNat_add]
    simpa [Nat.mod_eq_of_lt small] using entry.contextValid
  have span : ∀ n < 8, (contextLoan s).Contains (scratch s + 8#64 + BitVec.ofNat 64 n) ∨
      (lookupLoan s).Contains (scratch s + 8#64 + BitVec.ofNat 64 n) := by
    intro n hn
    exact Or.inl (Discv5.Bucket.X86_64.offset_in valid hn)
  intro e member
  simp only [equalSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact loan_read_granted entry 10 _ span
  all_goals exact plain_event_granted entry _

theorem call_event_granted {a : Authority} {s : Cpu} (entry : Entry a s) (i : Site)
    (length : (instructionAt i).len = 5) :
    EventGranted a s ⟨sitePC s.rip i, 5, none, some (Discv5.Bucket.X86_64.spillAddress s 8, 8)⟩ := by
  have span : Span (stack s) (Discv5.Bucket.X86_64.spillAddress s 8) 8 := by
    intro n hn
    exact slot_inside entry (by decide) (by decide) hn
  simpa only [length] using stack_write_granted entry i _ span

end Discv5.CandidateInsert.X86_64
