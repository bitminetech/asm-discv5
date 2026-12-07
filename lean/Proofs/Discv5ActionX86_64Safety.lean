import Proofs.Discv5ActionX86_64Run

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)

set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

theorem code_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    Span (callerCode s) (sitePC s.rip i) instructions[i]!.len := by
  have fit : ∀ j : Site, offsets[j]! + instructions[j]!.len ≤ 100 := by decide +kernel
  exact group_span entry.callerValid (fit i)

theorem BodyGranted.code {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    ∀ n < instructions[i]!.len, let p := sitePC s.rip i + BitVec.ofNat 64 n
      (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true := by
  intro n hn p
  have found := code_span entry i n hn
  exact ⟨found, entry.codeGrant p (.inl found)⟩

theorem BodyGranted.plain {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    BodyGranted g s (plain s i) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h

theorem BodyGranted.reading {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) (p : Address) (span : ∀ n < 8, ReadZone s (p + BitVec.ofNat 64 n)) :
    BodyGranted g s (readAccess s i p) := by
  refine ⟨BodyGranted.code entry i, ?_, fun _ _ h => nomatch h⟩
  intro addr w hit
  change some (p, 8) = some (addr, w) at hit
  cases hit
  intro n hn q
  have present := span n hn
  refine ⟨present, ?_⟩
  rcases present with stk | ret | ctx | buf
  · have policy := entry.writeStack q stk
    exact ⟨policy.1, policy.2.2⟩
  · exact entry.readReturn q ret
  · exact entry.readContext q ctx
  · have policy := entry.actionGrant q buf
    exact ⟨policy.1, policy.2.2⟩

theorem BodyGranted.writing {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) (p : Address) (span : ∀ n < 8, WriteZone s (p + BitVec.ofNat 64 n)) :
    BodyGranted g s (writeAccess s i p) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro _ _ h
    cases h
  intro addr w hit
  change some (p, 8) = some (addr, w) at hit
  cases hit
  intro n hn q
  have present := span n hn
  refine ⟨present, ?_⟩
  rcases present with stk | buf
  · exact (entry.writeStack q stk).2
  · exact (entry.actionGrant q buf).2

theorem spill_events_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (n : Nat) (fit : n ≤ 6) : ∀ e ∈ spillTrace s n, BodyGranted g s e := by
  induction n with
  | zero => simp [spillTrace]
  | succ n ih =>
    intro e member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) e head
    · rw [List.mem_singleton] at tail
      subst e
      let i : Site := ⟨n, by omega⟩
      have len : instructions[n]!.len = if n < 2 then 1 else 2 := by
        have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases each with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have shape : writeAccess s i (spillAddress s (n+1)) = spillEvent s n := by
        change (⟨s.rip + BitVec.ofNat 64 offsets[n]!, instructions[n]!.len, none,
          some (spillAddress s (n+1), 8)⟩ : Access) = _
        rw [len]
        rfl
      rw [← shape]
      exact .writing entry i _ fun j hj => .inl (spill_span entry (by omega) (by omega) j hj)

theorem initial_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ∀ e ∈ initialTrace s, BodyGranted g s e := by
  intro e inTrace
  unfold initialTrace at inTrace
  simp only [List.mem_append, headerTrace, capacityTrace, List.mem_cons, List.not_mem_nil, or_false] at inTrace
  rcases inTrace with ((spill | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl)
  · exact spill_events_granted entry 6 (by decide) e spill
  · exact BodyGranted.plain entry 6
  · exact .plain entry 7
  · exact .plain entry 8
  · exact .plain entry 9
  · exact .reading entry 10 _ fun i h => .inr (.inr (.inl (scratch_span entry i h)))
  · exact .reading entry 11 _ fun i h => .inr (.inr (.inr (count_span entry i h)))
  · exact .reading entry 12 _ fun i h => .inr (.inr (.inr (capacity_span entry i h)))
  · exact .plain entry 13
  · exact .plain entry 14
  · exact .plain entry 15
  · exact .plain entry 16
  · exact .plain entry 17

theorem reserve_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ∀ e ∈ reserveTrace s, BodyGranted g s e := by
  intro e present
  simp only [reserveTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .plain entry 18
  · exact .plain entry 19
  · exact .writing entry 20 _ fun i h => .inr (count_span entry i h)
  · exact .plain entry 21
  · exact .plain entry 22
  · exact .writing entry 23 _ fun i h => .inl (spill_span entry (n := 8) (by decide) (by decide) i h)

theorem emit_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    ∀ e ∈ emitTrace s, BodyGranted g s e := by
  intro e present
  simp only [emitTrace, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · apply BodyGranted.writing entry 24
    intro i h
    exact .inr (output_span entry space i (by have : 16 ≤ size s := entry.requestHeader; omega))
  · exact .writing entry 25 _ fun i h => .inr (output_address_header entry space 8 (by decide) i h)
  · exact .plain entry 26

theorem pops_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (n : Nat) (fit : n ≤ 6) : ∀ e ∈ popTrace s n, BodyGranted g s e := by
  induction n with
  | zero => simp [popTrace]
  | succ n ih =>
    intro e member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) e head
    · rw [List.mem_singleton] at tail
      subst e
      let i : Site := ⟨28+n, by omega⟩
      have len : instructions[28+n]!.len = if n < 4 then 2 else 1 := by
        have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases each with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have shape : readAccess s i (spillAddress s (6-n)) = popEvent s n := by
        change (⟨s.rip + BitVec.ofNat 64 offsets[28+n]!, instructions[28+n]!.len,
          some (spillAddress s (6-n), 8), none⟩ : Access) = _
        rw [len]
        rfl
      rw [← shape]
      exact .reading entry i _ fun j hj => .inl (spill_span entry (by omega) (by omega) j hj)

theorem returned_granted {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ∀ e ∈ returnTrace s, BodyGranted g s e := by
  intro e inTrace
  simp only [returnTrace, List.mem_append, List.mem_singleton] at inTrace
  rcases inTrace with (rfl | pops) | rfl
  · exact .plain entry 27
  · exact pops_granted entry 6 (by decide) e pops
  · exact .reading entry 34 _ fun i h => .inr (.inl (offset_in entry.returnValid h))

theorem zero_granted {g : Grants} {extent : Nat} {s : Cpu}
    (callee : Equal Discv5.Zero.X86_64.requirements) (entry : Entry g extent s) (space : size s ≤ available s) :
    ∀ e ∈ zeroTrace s, ChildGranted g s e := by
  let boundary := zero_entry entry space
  have events := (callee.memorySafety g _ _ _ boundary (zero_run entry space)).1
  intro e present
  obtain ⟨fetch, reads, writes⟩ := events e present
  refine ⟨?_, ?_, ?_⟩
  · intro i hi p
    have found := (fetch i hi).1
    exact ⟨found, entry.codeGrant p (.inr found)⟩
  · intro a w read i hi p
    have found := child_slot entry p ((reads a w read).2.2 i hi).1
    have policy := entry.writeStack p found
    exact ⟨found, policy.1, policy.2.2⟩
  · intro a write
    have found := child_output entry space a (writes a write).1
    exact ⟨found, (entry.actionGrant a found).2⟩

theorem whole_granted {g : Grants} {extent : Nat} {s : Cpu}
    (callee : Equal Discv5.Zero.X86_64.requirements) (entry : Entry g extent s) :
    (∀ e ∈ (canonicalTrace s).body, BodyGranted g s e) ∧
    (∀ e ∈ (canonicalTrace s).child, ChildGranted g s e) := by
  by_cases space : size s ≤ available s
  · simp only [canonicalTrace, if_pos space, Transcript.body, Transcript.child]
    refine ⟨?_, zero_granted callee entry space⟩
    intro e member
    simp only [List.mem_append] at member
    rcases member with (initial | reserve) | (emit | back)
    · exact initial_granted entry e initial
    · exact reserve_granted entry e reserve
    · exact emit_granted entry space e emit
    · exact returned_granted entry e back
  · simp only [canonicalTrace, if_neg space, Transcript.body, Transcript.child]
    refine ⟨?_, by simp⟩
    intro e member
    rcases List.mem_append.mp member with initial | back
    · exact initial_granted entry e initial
    · exact returned_granted entry e back

theorem footprint_protected {g : Grants} {s : Cpu} {trace : Transcript}
    (body : ∀ e ∈ trace.body, BodyGranted g s e) (child : ∀ e ∈ trace.child, ChildGranted g s e)
    (a : Address) (belongs : Footprint s trace a) : Protected s a ∨ a = continuation s := by
  rcases belongs with ⟨e, inTrace, ⟨i, hi, rfl⟩ | ⟨p, w, read | write, i, hi, rfl⟩⟩ |
      ⟨e, inTrace, ⟨i, hi, rfl⟩ | ⟨p, w, read, i, hi, rfl⟩ | write⟩ | continuation
  · exact .inl (.inl (((body e inTrace).1 i hi).1))
  · exact .inl (.inr (.inr (((body e inTrace).2.1 p w read i hi).1)))
  · rcases ((body e inTrace).2.2 p w write i hi).1 with stk | out
    · exact .inl (.inr (.inr (.inl stk)))
    · exact .inl (.inr (.inr (.inr (.inr (.inr out)))))
  · exact .inl (.inr (.inl (((child e inTrace).1 i hi).1)))
  · exact .inl (.inr (.inr (.inl (((child e inTrace).2.1 p w read i hi).1))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (((child e inTrace).2.2 a write).1))))))
  · exact .inr continuation

end Discv5.Action.X86_64
