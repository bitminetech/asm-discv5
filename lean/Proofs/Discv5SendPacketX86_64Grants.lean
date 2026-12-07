import Proofs.Discv5SendPacketX86_64Result

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)
open Discv5.Action.X86_64 (Span group_span)

set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

theorem code_span {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (i : Site) :
    Span (callerCode s) (sitePC s.rip i) instructions[i]!.len := by
  have fit : ∀ j : Site, offsets[j]! + instructions[j]!.len ≤ 110 := by decide +kernel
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
    (i : Site) (p : Address) (span : ∀ n < 8, ((stack s).Contains (p + BitVec.ofNat 64 n) ∨ (returnSlot s).Contains (p + BitVec.ofNat 64 n) ∨ (lengthWord s).Contains (p + BitVec.ofNat 64 n))) :
    BodyGranted g s (readAccess s i p) := by
  refine ⟨BodyGranted.code entry i, ?_, ?_⟩
  · intro addr w hit
    change some (p, 8) = some (addr, w) at hit
    cases hit
    intro n hn q
    have present := span n hn
    refine ⟨present, ?_⟩
    rcases present with stk | ret | len
    · have policy := entry.stackGrant q (.inl stk)
      exact ⟨policy.1, policy.2.2⟩
    · exact entry.readGrant (returnSlot s) (by simp) q ret
    · exact entry.readGrant (lengthWord s) (by simp) q len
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
  rcases h with spills | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact spill_events_granted entry 6 (by decide) e spills
  · exact .plain entry 6
  · exact .plain entry 7
  · exact .plain entry 8
  · exact .plain entry 9
  · exact .reading entry 10 _ (fun j fit => .inr (.inr (offset_in (entry.readValid (lengthWord s) (by simp)) fit)))
  · exact .plain entry 11
  · exact .plain entry 12
  · exact .plain entry 13
  · exact .stackWrite entry 14 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem endpoint_granted {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    ∀ e ∈ endpointTrace s, BodyGranted g s e := by
  intro e h
  simp only [endpointTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .plain entry 15
  · exact .plain entry 16
  · exact .plain entry 17
  · exact .plain entry 18
  · exact .plain entry 19
  · exact .plain entry 20
  · exact .stackWrite entry 21 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem packet_granted {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    ∀ e ∈ packetTrace s (actionBytes s).base, BodyGranted g s e := by
  intro e h
  simp only [packetTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact BodyGranted.writing entry fits 22 _ (fun i hi =>
      .inr (group_span (action_valid entry fits) (off := 48) (n := 8) (by
        change 48 + 8 ≤ length (packetLength s)
        have h := (packet_length_bounds (packetLength s)).1
        omega) i hi))
  · exact .plain entry 23
  · exact .plain entry 24
  · exact .plain entry 25
  · exact .stackWrite entry 26 _ (spill_span entry (n := 8) (by decide) (by decide))

theorem nested_action_grants {g : Grants} {actual : Nat} {s a : Cpu}
    {trace : Discv5.Action.X86_64.Transcript}
    (action : CheckedAction) (entry : Entry g actual s)
    (acted : Discv5.Action.X86_64.Completed (actionEntryState s) a trace) :
    (∀ e ∈ trace.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.child, NestedZeroGranted g s e) := by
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
  obtain ⟨actionSafe, zeroSafe⟩ := action.memorySafety g actual u a trace (action_entry entry) acted
  refine ⟨?_, ?_⟩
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
theorem nested_copy_grants {g : Grants} {s c t : Cpu} {resume : Address}
    {trace : List Discv5.Copy.X86_64.Observation} (copy : CheckedCopy)
    (entry : Discv5.Copy.X86_64.Entry (copyGrants g) (copyCall s c resume))
    (completed : Discv5.Copy.X86_64.Completed (copyCall s c resume) t trace)
    (source : Region) (src : Discv5.Copy.X86_64.source (copyCall s c resume) = source)
    (dst : ∀ a, (Discv5.Copy.X86_64.destination (copyCall s c resume)).Contains a → (actionBytes s).Contains a) :
    ∀ e ∈ trace, NestedCopyGranted g s source e := by
  intro e h
  obtain ⟨fetch, reads, writes⟩ := (copy.memorySafety (copyGrants g) _ t trace entry completed).1 e h
  refine ⟨fetch, ?_, ?_⟩
  · intro a n event i hi p
    obtain ⟨region, readable⟩ := reads a n event i hi
    refine ⟨?_, readable⟩
    rcases region with sourced | slot
    · exact .inl (src ▸ sourced)
    · right
      change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 8 at slot
      change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 64
      omega
  · intro a h
    obtain ⟨zone, writable⟩ := writes a h
    exact ⟨dst a zone, writable⟩

theorem memory_grants (action : CheckedAction) (copy : CheckedCopy) : requirements.memorySafety := by
  intro g actual s t trace entry completed
  by_cases fits : Fits s
  · obtain ⟨u, events, ⟨run⟩⟩ := accepted_run action copy entry fits
    obtain ⟨rfl, rfl⟩ := completed_unique action entry completed run.completed
    obtain ⟨act, zero⟩ := nested_action_grants action entry run.actionRun
    refine ⟨?_, act, zero, ?_, ?_⟩
    · intro e h
      simp only [Transcript.body, List.mem_append, run.before, run.endpointSetup, run.packetSetup, run.after] at h
      rcases h with ((h | h) | h) | h
      · exact prelude_granted entry e h
      · exact endpoint_granted entry e h
      · exact packet_granted entry fits e h
      · exact returned_granted entry e h
    · exact nested_copy_grants copy run.firstEntry run.firstRun (endpoint s)
        (endpoint_copy_source run.endpointSource) (endpoint_copy_span entry fits run.allocation)
    · exact nested_copy_grants copy run.secondEntry run.secondRun (input s)
        (packet_copy_source run.packetBaseReg run.packetLengthReg)
        (packet_copy_span entry fits run.outputReg run.packetLengthReg)
  · obtain ⟨u, events, ⟨run⟩⟩ := rejected_run action entry fits
    obtain ⟨rfl, rfl⟩ := completed_unique action entry completed run.completed
    obtain ⟨act, zero⟩ := nested_action_grants action entry run.actionRun
    refine ⟨?_, act, zero, ?_, ?_⟩
    · intro e h
      simp only [Transcript.body, List.mem_append, run.before, run.branch, run.packetSetup, run.after,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h | (rfl | rfl)) | h
      · exact prelude_granted entry e h
      · exact .plain entry 15
      · exact .plain entry 16
      · exact returned_granted entry e h
    · simp [run.endpointCopy]
    · simp [run.packetCopy]

end Discv5.SendPacket.X86_64
