import Proofs.Discv5EmitFoundX86_64Shape
import Requirements.Discv5EmitFoundX86_64Access

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)
open Discv5.Action.X86_64 (Span group_span)

attribute [local irreducible] byteList

set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

theorem code_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    Span (callerCode s) (sitePC s.rip i) instructions[i]!.len := by
  have fit : ∀ j : Site, offsets[j]! + instructions[j]!.len ≤ 116 := by decide +kernel
  exact group_span (entry.codeValid (callerCode s) (by simp [imageRegions])) (fit i)

theorem BodyGranted.code {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    ∀ n < instructions[i]!.len, let p := sitePC s.rip i + BitVec.ofNat 64 n
      (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true := by
  intro n hn p
  have found := code_span entry i n hn
  exact ⟨found, entry.codeGrant (callerCode s) (by simp [imageRegions]) p found⟩

theorem BodyGranted.plain {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    BodyGranted g s (plain s i) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h

theorem BodyGranted.reading {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) (p : Address) (span : ∀ n < 8, ((stack s).Contains (p + BitVec.ofNat 64 n) ∨ (returnSlot s).Contains (p + BitVec.ofNat 64 n) ∨ (headerLoan s).Contains (p + BitVec.ofNat 64 n))) :
    BodyGranted g s (readAccess s i p) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro addr w hit
    change some (p, 8) = some (addr, w) at hit
    cases hit
    intro n hn q
    have present := span n hn
    refine ⟨present, ?_⟩
    rcases present with stk | ret | hdr
    · have policy := entry.stackGrant q (.inl stk)
      exact ⟨policy.1, policy.2.2⟩
    · exact entry.readGrant (returnSlot s) (by simp) q ret
    · exact entry.readGrant (headerLoan s) (by simp) q hdr
  · intro _ _ h
    cases h

theorem BodyGranted.writing {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (fits : Fits s)
    (i : Site) (p : Address) (span : ∀ n < 8, ((stack s).Contains (p + BitVec.ofNat 64 n) ∨ (actionBytes s).Contains (p + BitVec.ofNat 64 n))) :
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
  · exact (entry.stackGrant q (.inl stk)).2
  · exact (entry.actionGrant q (action_in_loan entry fits q buf)).2

theorem BodyGranted.stackWrite {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Site) (p : Address) (span : ∀ n < 8, (stack s).Contains (p + BitVec.ofNat 64 n)) :
    BodyGranted g s (writeAccess s i p) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro _ _ h
    cases h
  intro a n h
  cases h
  intro j hj
  exact ⟨.inl (span j hj), (entry.stackGrant _ (.inl (span j hj))).2⟩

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
      exact .stackWrite entry i _ fun j hj => spill_span entry (by omega) (by omega) j hj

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
  · exact .reading entry 34 _ fun i h => .inr (.inl (offset_in (entry.readValid (returnSlot s) (by simp)) h))

theorem prelude_granted {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    ∀ e ∈ enterTrace s, BodyGranted g s e := by
  intro e h
  simp only [enterTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with spills | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact spill_events_granted entry 6 (by decide) e spills
  · exact .plain entry 6
  · exact .plain entry 7
  · exact .plain entry 8
  · apply BodyGranted.reading entry 9 _
    intro j fit
    have address : (headerLoan s).base + 8#64 = lengthField s := by
      change (byteList s + 8#64) + 8#64 = byteList s + 16#64
      rw [BitVec.add_assoc]
      rfl
    rw [← address]
    exact .inr (.inr (group_span (entry.readValid (headerLoan s) (by simp)) (off := 8) (n := 8) (by change 8 + 8 ≤ 16; decide) j fit))
  · exact .plain entry 10
  · exact .plain entry 11
  · exact .plain entry 12
  · exact .stackWrite entry 13 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem identifier_granted {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) : ∀ e ∈ identifierTrace s v, BodyGranted g s e := by
  intro e h
  simp only [identifierTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .plain entry 14
  · exact .plain entry 15
  · exact .plain entry 16
  · apply BodyGranted.writing entry fits 17 _
    rw [out]
    exact fun i hi => .inr (group_span (action_valid entry fits) (off := 48) (n := 8) (by change 56 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) i hi)
  · exact .plain entry 18
  · exact .plain entry 19
  · exact .plain entry 20
  · exact .stackWrite entry 21 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem record_setup_granted {g : Grants} {actual : Nat} {s w : Cpu} (entry : Entry g actual s)
    (base : w.regs.rbx = byteList s) : ∀ e ∈ recordSetupTrace s w, BodyGranted g s e := by
  intro e h
  simp only [recordSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .plain entry 22
  · apply BodyGranted.reading entry 23 _
    rw [base]
    exact fun i hi => .inr (.inr (offset_in (entry.readValid (headerLoan s) (by simp)) (by change i < 16; omega)))
  · exact .plain entry 24
  · exact .plain entry 25
  · exact .stackWrite entry 26 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem memory_grants (action : CheckedAction) (copy : CheckedCopy) :
    ∀ g actual s t trace, Entry g actual s → Completed s t trace →
      (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
      (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧
      (∀ e ∈ trace.idCopy, NestedCopyGranted g s e) ∧ (∀ e ∈ trace.copy, NestedCopyGranted g s e) := by
  intro g actual s t trace entry completed
  obtain ⟨pre, ending, ⟨a, acted⟩, branch⟩ := shape action copy entry completed
  let u := actionEntryState s
  obtain ⟨scratch, buffer, capacity, _⟩ := decoded_entry entry
  have ctx : Discv5.Action.X86_64.scratchLoan u = Discv5.Action.X86_64.scratchLoan s := by
    unfold Discv5.Action.X86_64.scratchLoan
    rw [scratch]
  have loan : Discv5.Action.X86_64.loan u = Discv5.Action.X86_64.loan s := by
    unfold Discv5.Action.X86_64.loan
    rw [buffer, capacity]
  have stk : Discv5.Action.X86_64.stack u = actionStack s := by
    change Region.mk (s.regs.rsp - 64#64 - 64#64) 64 = Region.mk (s.regs.rsp - 128#64) 64
    rw [BitVec.sub_sub]
    rfl
  have callSlot {p : Address} (inside : (Discv5.Action.X86_64.returnSlot u).Contains p) : (stack s).Contains p := by
    change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 8 at inside
    change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 64
    omega
  obtain ⟨actionSafe, zeroSafe⟩ := action.memorySafety g actual u a trace.action (action_entry entry) acted
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e h
    simp only [Transcript.body, List.mem_append, pre, ending] at h
    rcases h with ((before | identifier) | setup) | back
    · exact prelude_granted entry e before
    · by_cases fits : Fits s
      · rw [if_pos fits] at branch
        obtain ⟨v, _, _, shape', _, out, _⟩ := branch
        rw [shape'] at identifier
        exact identifier_granted entry fits out e identifier
      · rw [if_neg fits] at branch
        rw [branch.1] at identifier
        simp only [List.mem_cons, List.not_mem_nil, or_false] at identifier
        rcases identifier with rfl | rfl
        · exact .plain entry 14
        · exact .plain entry 15
    · by_cases fits : Fits s
      · rw [if_pos fits] at branch
        obtain ⟨_, v, _, _, shape', _, _, _, base, _⟩ := branch
        rw [shape'] at setup
        exact record_setup_granted entry base e setup
      · rw [if_neg fits] at branch
        rw [branch.2.2.1] at setup
        contradiction
    · exact returned_granted entry e back
  · intro e h
    obtain ⟨fetch, reads, writes⟩ := actionSafe e h
    refine ⟨fetch, ?_, ?_⟩
    · intro addr width h i hi p
      obtain ⟨zone, permit⟩ := reads addr width h i hi
      change Discv5.Action.X86_64.ReadZone u p at zone
      unfold Discv5.Action.X86_64.ReadZone at zone
      rw [stk, ctx, loan] at zone
      refine ⟨?_, permit⟩
      rcases zone with stackHit | slotHit | scratchHit | bufferHit
      · exact .inl stackHit
      · exact .inr (.inl (callSlot slotHit))
      · exact .inr (.inr (.inl scratchHit))
      · exact .inr (.inr (.inr bufferHit))
    · intro addr width h i hi p
      obtain ⟨zone, permit⟩ := writes addr width h i hi
      change Discv5.Action.X86_64.WriteZone u p at zone
      unfold Discv5.Action.X86_64.WriteZone at zone
      rw [stk, loan] at zone
      exact ⟨zone, permit⟩
  · intro e h
    obtain ⟨fetch, reads, writes⟩ := zeroSafe e h
    refine ⟨fetch, ?_, ?_⟩
    · intro addr width h i hi p
      obtain ⟨stackHit, permit⟩ := reads addr width h i hi
      change (Discv5.Action.X86_64.stack u).Contains p at stackHit
      rw [stk] at stackHit
      exact ⟨stackHit, permit⟩
    · intro p h
      obtain ⟨loanHit, permit⟩ := writes p h
      rw [loan] at loanHit
      exact ⟨loanHit, permit⟩
  · intro e h
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      obtain ⟨v, w, _, _, _, out, scratch, _, _, _, _, valid, copied, _⟩ := branch
      let c := idEntryState s v
      obtain ⟨fetch, reads, writes⟩ := (copy.memorySafety (copyGrants g) c w trace.idCopy valid copied).1 e h
      refine ⟨fetch, ?_, ?_⟩
      · intro addr width h i hi p
        obtain ⟨zone, permit⟩ := reads addr width h i hi
        refine ⟨?_, permit⟩
        rcases zone with sourceHit | stackHit
        · have eq : Discv5.Copy.X86_64.source c = idLoan s := by
            change Region.mk (v.regs.r15 + 2264#64) 32 = idLoan s
            rw [scratch]
            rfl
          exact .inr (.inl (eq ▸ sourceHit))
        · exact .inr (.inr (callSlot stackHit))
      · intro a h
        obtain ⟨inRegion, permit⟩ := writes a h
        exact ⟨id_destination_subset entry fits out a inRegion, permit⟩
    · rw [if_neg fits] at branch
      rw [branch.2.1] at h
      contradiction
  · intro e h
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      obtain ⟨v, w, z, _, _, _, _, out, source, offset, len, _, _, valid, copied⟩ := branch
      let c := recordEntryState s w
      obtain ⟨fetch, reads, writes⟩ := (copy.memorySafety (copyGrants g) c z trace.copy valid copied).1 e h
      refine ⟨fetch, ?_, ?_⟩
      · intro addr width h i hi p
        obtain ⟨zone, permit⟩ := reads addr width h i hi
        refine ⟨?_, permit⟩
        rcases zone with sourceHit | stackHit
        · have eq : Discv5.Copy.X86_64.source c = input s := by
            change Region.mk (w.mem.readSize .q (w.regs.rbx + 8#64) + w.regs.rbx) w.regs.rbp.toNat = input s
            rw [source, show byteList s + 8#64 = offsetField s from rfl, offset, len]
            unfold input
            rw [BitVec.add_comm]
            rfl
          exact .inl (eq ▸ sourceHit)
        · exact .inr (.inr (callSlot stackHit))
      · intro a h
        obtain ⟨inRegion, permit⟩ := writes a h
        exact ⟨record_destination_subset entry fits out len a inRegion, permit⟩
    · rw [if_neg fits] at branch
      rw [branch.2.2.2] at h
      contradiction

end Discv5.EmitFound.X86_64
