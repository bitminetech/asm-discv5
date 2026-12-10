import Proofs.Discv5NodeAddX86_64Progress
import Proofs.Discv5NodeAddEthLib

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- A checked ENR with no usable endpoint is omitted by the protocol reference. -/
theorem rejected_reference {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (reject : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 = 0#64) :
    reference (view s) (decodedRecord s enr) = .omit := by
  obtain ⟨ip4, ip6, udp4, udp6, layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  unfold reference
  change (match udpProjection enr with | .error _ => Decision.omit | .ok (selected, ep) => _) = _
  rw [projected]
  simp [reject]

/-- The actual rejected-endpoint execution realizes the reference omission,
returns zero, and leaves all bytes outside its private stack unchanged. -/
theorem native_rejected_reference {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (reject : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 = 0#64) :
    reference (view s) (decodedRecord s enr) = .omit ∧
    ∃ t events, Replay s.rip (continuation s) s events t ∧
      t.rip = continuation s ∧ t.regs.rax = 0#64 ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      Nonvolatile s t ∧ (∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p) ∧
      events.length ≤ 55 := by
  refine ⟨rejected_reference entry reject, ?_⟩
  obtain ⟨t, events, path, rip, value, rsp, rbx, rbp, r12, r13, r14, r15, frame, bound⟩ :=
    rejected_execution entry reject
  exact ⟨t, events, path, rip, value, rsp, ⟨rbx, rbp, r12, r13, r14, r15⟩, frame, bound⟩

theorem node_id_bytes_injective {a b : NodeId} (same : ∀ i < 32, idBytes a i = idBytes b i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let i := 31 - bit / 8
  let k := bit % 8
  have range : i < 32 := by dsimp [i]; omega
  have narrow : k < 8 := Nat.mod_lt _ (by decide)
  have index : 8 * (31 - i) + k = bit := by dsimp [i, k]; omega
  have observe := congrArg (fun byte : BitVec 8 => byte.getLsbD k) (same i range)
  simp only [idBytes, BitVec.getLsbD_extractLsb', narrow, decide_true, Bool.true_and, index] at observe
  exact observe

theorem self_reference {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (self : Discv5.Reference.byteEqual
      (fun i => s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 i))
      (fun i => s.mem.read (enrBase s + BitVec.ofNat 64 i)) 32 ≠ 0#64) :
    reference (view s) (decodedRecord s enr) = .omit := by
  have same : ∀ i < 32, s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 i) =
      s.mem.read (enrBase s + BitVec.ofNat 64 i) := by
    intro i hi
    apply Classical.byContradiction
    intro different
    exact self ((Discv5.Reference.byteEqual_eq_zero_iff _ _ _).mpr ⟨i, hi, different⟩)
  have identity : (view s).localId = (decodedRecord s enr).id := by
    apply node_id_bytes_injective
    intro i hi
    change idBytes (Discv5.LogDistance.X86_64.readNodeId s.mem (stateBase s + 72#64)) i =
      idBytes (Discv5.LogDistance.X86_64.readNodeId s.mem (enrBase s)) i
    rw [node_id_at _ _ hi, node_id_at _ _ hi]
    exact same i hi
  obtain ⟨ip4, ip6, udp4, udp6, layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  unfold reference
  change (match udpProjection enr with | .error _ => Decision.omit | .ok (selected, ep) => _) = _
  rw [projected]
  simp [identity]

theorem native_self_reference {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (self : Discv5.Reference.byteEqual
      (fun i => s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 i))
      (fun i => s.mem.read (enrBase s + BitVec.ofNat 64 i)) 32 ≠ 0#64) :
    reference (view s) (decodedRecord s enr) = .omit ∧
    ∃ t events, Replay s.rip (continuation s) s events t ∧
      t.rip = continuation s ∧ t.regs.rax = 0#64 ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      Nonvolatile s t ∧ (∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p) ∧
      events.length ≤ 359 := by
  refine ⟨self_reference entry self, ?_⟩
  obtain ⟨t, events, path, rip, value, rsp, rbx, rbp, r12, r13, r14, r15, frame, bound⟩ :=
    self_rejected_execution entry accepted self
  exact ⟨t, events, path, rip, value, rsp, ⟨rbx, rbp, r12, r13, r14, r15⟩, frame, bound⟩

/-- Reference routing for a found nonlocal record, with the endpoint decoded
from the same checked ENR supplied to the native call. -/
theorem reference_known {g : Grants} {s : Cpu} {i : Nat} (entry : Entry g s enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (different : (view s).localId ≠ (decodedRecord s enr).id)
    (selected : findIndex s enr = some i) :
    reference (view s) (decodedRecord s enr) =
      if ((view s).slots i).sequence.toNat < enr.seq.toNat &&
        fits (view s) (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).2
          (((view s).slots i).bucket.zeroExtend 64) (slotAddress (view s) i)
      then .refresh i (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).2 else .retain i := by
  obtain ⟨ip4, ip6, udp4, udp6, layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  unfold reference
  change (match udpProjection enr with | .error _ => Decision.omit | .ok (selected, ep) => _) = _
  rw [projected]
  simp only [different, or_false]
  have accepted' : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0 := by simpa using accepted
  rw [if_neg accepted']
  change (match findIndex s enr with | some _ => _ | none => _) = _
  rw [selected]
  rfl

theorem known_reference_pointer {g : Grants} {s : Cpu} {i : Nat} (entry : Entry g s enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (different : (view s).localId ≠ (decodedRecord s enr).id)
    (selected : findIndex s enr = some i) :
    (match reference (view s) (decodedRecord s enr) with
      | .omit => 0#64
      | .retain j | .refresh j _ | .install j _ _ _ => slotAddress (view s) j) =
      slotAddress (view s) i := by
  rw [reference_known entry accepted different selected]
  cases h : (decide (((view s).slots i).sequence.toNat < enr.seq.toNat) &&
    fits (view s) (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).2
      (((view s).slots i).bucket.zeroExtend 64) (slotAddress (view s) i)) <;> simp [h]

theorem different_of_equal_zero {s : Cpu} {enr : EthLib.Networking.Enr.Enr}
    (zero : Discv5.Reference.byteEqual
      (fun i => s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 i))
      (fun i => s.mem.read (enrBase s + BitVec.ofNat 64 i)) 32 = 0#64) :
    (view s).localId ≠ (decodedRecord s enr).id := by
  intro identity
  have same : ∀ i, i < 32 → s.mem.read (stateBase s + 72#64 + BitVec.ofNat 64 i) =
      s.mem.read (enrBase s + BitVec.ofNat 64 i) := by
    intro i hi
    have eq := congrArg (fun id => idBytes id i) identity
    change idBytes (Discv5.LogDistance.X86_64.readNodeId s.mem (stateBase s + 72#64)) i =
      idBytes (Discv5.LogDistance.X86_64.readNodeId s.mem (enrBase s)) i at eq
    simpa only [node_id_at _ _ hi] using eq
  have one := (Discv5.Reference.byteEqual_eq_one_iff _ _ _).mpr same
  rw [zero] at one
  exact (by decide : (0#64) ≠ 1#64) one

theorem native_known_reference_pointer {g : Grants} {initial : Cpu} {i : Nat}
    (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (selected : findIndex initial enr = some i) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.regs.rax = (match reference (view initial) (decodedRecord initial enr) with
        | .omit => 0#64
        | .retain j | .refresh j _ | .install j _ _ _ => slotAddress (view initial) j) ∧
      Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨slotAddress (view initial) i,448⟩ : Region).Contains p →
        finished.mem.read p = initial.mem.read p) ∧ trace.length ≤ 256970 := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, setupLength⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, equalDone, equalPath, equalLength, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨_, findSetup, _, findLength⟩ := find_prepare entry run equalDone different'
  have findCall := native_find_call entry run equalDone different'
  obtain ⟨found, childEvents, events, findDone, findPath, _, findBound, _, _, _, _⟩ :=
    native_find_completed entry run equalDone
  have before :=  ((((((native_frame entry).append (native_setup entry).1).append
    (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
  have upToFind := (before.append findSetup).append findCall |>.append findPath
  obtain ⟨finished, trace, tail, result, rsp, rip, kept, _, frame, bound⟩ :=
    native_known_completed entry run equalDone findDone accepted selected
  refine ⟨finished, _, upToFind.append tail, rip, rsp, ?_, kept, frame, ?_⟩
  · rw [known_reference_pointer entry accepted (different_of_equal_zero different) selected]
    exact result
  · have endpointBound := Discv5.ENREndpoint.X86_64.expected_bound
      (Discv5.ENREndpoint.X86_64.fields (endpointCallState initial).mem
        (Discv5.ENREndpoint.X86_64.source (endpointCallState initial)))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, setupLength, equalLength, findLength]
    omega

theorem reference_absent {g : Grants} {s : Cpu} (entry : Entry g s enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (different : (view s).localId ≠ (decodedRecord s enr).id)
    (absent : findIndex s enr = none) :
    reference (view s) (decodedRecord s enr) =
      if fits (view s) (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).2
        (BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id)) 0
      then selectFree (view s)
        (BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id))
        (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).2
      else .omit := by
  obtain ⟨ip4, ip6, udp4, udp6, layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  unfold reference
  change (match udpProjection enr with | .error _ => Decision.omit | .ok (selected, ep) => _) = _
  rw [projected]
  simp only [different, or_false]
  have accepted' : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s))).1 ≠ 0 := by simpa using accepted
  rw [if_neg accepted']
  change (match findIndex s enr with | some _ => _ | none => _) = _
  rw [absent]

theorem native_admission_denied {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished path, Replay initial.rip (continuation initial) last path finished ∧
      finished.regs.rax = 0#64 ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 10 := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [denied, if_pos] at branch
  let s := (fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    have away := above_disjoint entry hp
    exact fits_result_above entry run equalDone done bucketDone accepted fitsDone away.1 away.2.1 away.2.2
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  obtain ⟨tail, finished, execution, value, stack, rip, kept, memory, tailLength⟩ := retain_finish entry branch.2 sp saved.1 saved.2
  refine ⟨finished, _, (test.append branch.1).append execution, ?_, stack, rip, kept, ?_, ?_⟩
  · simpa [s, fitsResultTest, testRegister, Cpu.setRip, denied] using value
  · intro p away
    rw [memory]
    change last.mem.read p = _
    exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.2 p away
  · simp [tailLength]

theorem denied_reference {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (different : (view initial).localId ≠ (decodedRecord initial enr).id)
    (absent : findIndex initial enr = none) (denied : last.regs.rax = 0#64) :
    reference (view initial) (decodedRecord initial enr) = .omit := by
  have correct := fits_result_reference entry run equalDone done bucketDone accepted fitsDone
  rw [denied] at correct
  simp only [bne_self_eq_false] at correct
  rw [reference_absent entry accepted different absent, ← correct]
  rfl

theorem count_bounded (s : Cpu) (bucket kind : Val) : (countView s bucket kind).count ≤ 442 := by
  have h := Discv5.Reference.NodeCount.prefix_count (fun i => ((view s).slots i).countView) bucket kind 442
  change (countView s bucket kind).count = _ at h
  rw [h]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)

theorem expected_count_nat (s : Cpu) (bucket kind : Val) :
    (expectedCount s bucket kind).1.toNat = (countView s bucket kind).count := by
  change (BitVec.ofNat 64 (countView s bucket kind).count).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := count_bounded s bucket kind
  omega

theorem select_free_pointer (s : Cpu) (bucket : Val) (ep : Discv5.ENREndpoint.Endpoint) :
    decisionPointer s (selectFree (view s) bucket ep) =
      if (countView s bucket 1).count < 16 then
        Discv5.Reference.NodeCount.resultAddress (tableBase s) (countView s bucket 1).free
      else if (countView s bucket 2).count < 10 then
        Discv5.Reference.NodeCount.resultAddress (tableBase s) (countView s bucket 2).free
      else Discv5.Reference.NodeCount.resultAddress (tableBase s) (countView s bucket 2).oldest := by
  unfold selectFree
  change decisionPointer s (if (countView s bucket 1).count < 16 then
    (match (countView s bucket 1).free with
      | none => .omit | some i => .install i 1 (bucket.truncate 8) ep)
    else (match (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
      else (countView s bucket 2).oldest) with
      | none => .omit | some i => .install i 2 (bucket.truncate 8) ep)) = _
  by_cases h : (countView s bucket 1).count < 16
  · simp only [if_pos h]
    cases (countView s bucket 1).free <;> rfl
  · simp only [if_neg h]
    by_cases j : (countView s bucket 2).count < 10
    · simp only [if_pos j]
      cases (countView s bucket 2).free <;> rfl
    · simp only [if_neg j]
      cases (countView s bucket 2).oldest <;> rfl

theorem expected_count_values {s counted : Cpu} {bucket kind : Val}
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount s bucket kind) :
    counted.regs.rax.toNat = (countView s bucket kind).count ∧
    counted.regs.rdx = Discv5.Reference.NodeCount.resultAddress (tableBase s) (countView s bucket kind).free ∧
    counted.regs.rcx = Discv5.Reference.NodeCount.resultAddress (tableBase s) (countView s bucket kind).oldest := by
  have count := congrArg Prod.fst value
  have free := congrArg (fun v => v.2.1) value
  have oldest := congrArg (fun v => v.2.2) value
  refine ⟨?_, ?_, ?_⟩
  · change counted.regs.rax = (expectedCount s bucket kind).1 at count
    rw [count, expected_count_nat]
  · simpa [Discv5.Requirements.NodeCount.X86_64.returnValues, expectedCount] using free
  · simpa [Discv5.Requirements.NodeCount.X86_64.returnValues, expectedCount] using oldest

theorem native_count_reference_pointer {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.regs.rax = decisionPointer initial (selectFree (view initial) result.regs.rax
        (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 8888 ∧ Rollback initial finished := by
  have values := expected_count_values value
  by_cases small : counted.regs.rax.toNat < 16
  · obtain ⟨finished, path, native, resultValue, stack, rip, kept, _, frame, bound, rollback⟩ :=
      native_first_selection entry run equalDone done bucketDone accepted fitsDone complete pc alive sp mem value small
    refine ⟨finished, path, native, ?_, stack, rip, kept, frame, by omega, rollback⟩
    rw [resultValue, select_free_pointer]
    have small' : (countView initial result.regs.rax 1).count < 16 := by rw [← values.1]; exact small
    rw [if_pos small', values.2.1]
  · have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
    obtain ⟨before, prep, cursor, prepLength⟩ := start.countSecondPrepare entry small
    have call := cursor.nativeSecondCountCall entry
    obtain ⟨second, st, completeSecond, childBound, valueSecond, pcSecond, aliveSecond, spSecond, memSecond⟩ :=
      count_second_completed entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    have pcEntry := (count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.2.1
    have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
        (countSecondCallState initial counted) st second := by rw [← pcEntry]; exact completeSecond.1
    obtain ⟨steps, native, liftLength⟩ := inline_count entry child
    have ref := valueSecond.trans (count_second_result entry run equalDone done bucketDone accepted fitsDone complete sp alive mem)
    have secondValues := expected_count_values ref
    obtain ⟨finished, tail, finish, resultValue, stack, rip, kept, _, frame, selectedBound, rollback⟩ :=
      native_replacement_selection entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
        completeSecond pcSecond aliveSecond spSecond memSecond ref
    refine ⟨finished, _, ((prep.append call).append native).append finish, ?_, stack, rip, kept, frame, ?_, rollback⟩
    · rw [resultValue, select_free_pointer]
      have large : ¬(countView initial result.regs.rax 1).count < 16 := by rw [← values.1]; exact small
      rw [if_neg large, secondValues.1, secondValues.2.1, secondValues.2.2]
    · simp only [List.length_append, List.length_cons, List.length_nil, prepLength, liftLength]
      change st.length ≤ 7965 at childBound
      omega

theorem native_absent_reference_pointer {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : (view initial).localId ≠ (decodedRecord initial enr).id)
    (absent : findIndex initial enr = none) :
    ∃ finished path, Replay initial.rip (continuation initial) found path finished ∧
      finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 121343 ∧ Rollback initial finished := by
  obtain ⟨before, prep, cursor, prepLength⟩ := bucket_prepare entry run equalDone done absent
  have call := native_bucket_call entry run equalDone done absent
  obtain ⟨bucket, childTrace, steps, bucketDone, nativeBucket, _, bucketBound, _, _, _, _, _⟩ :=
    native_bucket_completed entry run equalDone done
  obtain ⟨setup, prepFits, fitCursor, fitsPrepLength⟩ := fits_prepare entry run equalDone done bucketDone
  have callFits := native_fits_call entry run equalDone done bucketDone
  obtain ⟨last, fitTrace, nativeTrace, fitsDone, nativeFits, _, fitsBound, _, _, _, _, _⟩ :=
    native_fits_completed entry run equalDone done bucketDone accepted
  have path := ((((prep.append call).append nativeBucket).append prepFits).append callFits).append nativeFits
  by_cases denied : last.regs.rax = 0#64
  · obtain ⟨finished, tail, finish, resultValue, stack, rip, kept, frame, bound⟩ :=
      native_admission_denied entry run equalDone done bucketDone accepted fitsDone denied
    refine ⟨finished, _, path.append finish, ?_, stack, rip, kept, ?_, ?_, fun _ => frame⟩
    · rw [denied_reference entry run equalDone done bucketDone accepted fitsDone different absent denied]
      exact resultValue
    · intro p away _ _; exact frame p away
    · simp only [List.length_append, List.length_cons, List.length_nil, prepLength, fitsPrepLength]
      change nativeTrace.length ≤ 104412 at fitsBound
      omega
  · obtain ⟨before, countPrep, cursor, countPrepLength⟩ := count_prepare entry run equalDone done bucketDone accepted fitsDone denied
    have countCall := native_count_call entry run equalDone done bucketDone accepted fitsDone denied
    obtain ⟨counted, ct, complete, childBound, value, pc, alive, sp, mem⟩ :=
      count_completed entry run equalDone done bucketDone accepted fitsDone
    have pcEntry := (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.2
    have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
        (countCallState initial last) ct counted := by rw [← pcEntry]; exact complete.1
    obtain ⟨steps, native, liftLength⟩ := inline_count entry child
    have ref := value.trans (count_result entry run equalDone done bucketDone accepted fitsDone)
    obtain ⟨finished, tail, finish, resultValue, stack, rip, kept, frame, bound, rollback⟩ :=
      native_count_reference_pointer entry run equalDone done bucketDone accepted fitsDone complete pc alive sp mem ref
    refine ⟨finished, _, (((path.append countPrep).append countCall).append native).append finish,
      ?_, stack, rip, kept, frame, ?_, rollback⟩
    · have fitsValue := fits_result_reference entry run equalDone done bucketDone accepted fitsDone
      have bucketValue := X86_64.discv5_bucket.equal.reference (bucketAuthority g) _ _ _
        (bucket_entry entry run equalDone done) bucketDone
      rw [bucket_reference_original entry run equalDone done] at bucketValue
      rw [reference_absent entry accepted different absent, ← fitsValue]
      simp only [bne_iff_ne]
      rw [if_pos denied, ← bucketValue]
      exact resultValue
    · simp only [List.length_append, List.length_cons, List.length_nil, prepLength, fitsPrepLength,
        countPrepLength, liftLength]
      change nativeTrace.length ≤ 104412 at fitsBound
      change ct.length ≤ 7965 at childBound
      omega

/-- The complete actual x86 replay returns the protocol-selected address. -/
theorem native_reference_pointer {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ trace.length ≤ 256970 ∧ Rollback initial finished := by
  by_cases rejected : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 = 0#64
  · obtain ⟨reference, t, events, path, rip, value, rsp, kept, frame, bound⟩ := native_rejected_reference entry rejected
    refine ⟨t, events, path, rip, rsp, ?_, kept, ?_, by omega, fun _ => frame⟩
    · rw [reference]; exact value
    · intro p away _ _; exact frame p away
  · by_cases self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64
    · obtain ⟨reference, t, events, path, rip, value, rsp, kept, frame, bound⟩ := native_self_reference entry rejected self
      refine ⟨t, events, path, rip, rsp, ?_, kept, ?_, by omega, fun _ => frame⟩
      · rw [reference]; exact value
      · intro p away _ _; exact frame p away
    · have different : Discv5.Reference.byteEqual
          (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
          (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 = 0#64 := Classical.not_not.mp self
      cases selection : findIndex initial enr with
      | some i =>
        obtain ⟨finished, trace, path, rip, rsp, result, kept, frame, bound⟩ :=
          native_known_reference_pointer entry rejected different selection
        have address := result
        rw [known_reference_pointer entry rejected (different_of_equal_zero different) selection] at address
        refine ⟨finished, trace, path, rip, rsp, result, kept, ?_, bound, ?_⟩
        · intro p away selected _
          rw [address] at selected
          exact frame p away selected
        · intro rejectedResult
          have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selection
          exact False.elim ((find_slot_nonzero entry fit) (address.symm.trans rejectedResult))
      | none =>
        obtain ⟨child, run, childPath⟩ := endpoint_completed entry
        have status := congrArg Prod.fst run.2.2.2.2
        rw [endpoint_fields entry] at status
        change child.regs.rax = _ at status
        have accepted : child.regs.rax ≠ 0#64 := by rw [status]; exact rejected
        obtain ⟨_, setupPath, _, setupLength⟩ := equal_prepare entry run accepted
        have callPath := native_equal_call entry run accepted
        obtain ⟨final, sites, _, equalDone, equalPath, equalLength, semantic, _, _⟩ := equal_completed entry run
        have different' : final.regs.rax = 0#64 := by
          rw [semantic, equal_reference_original entry run]
          exact different
        obtain ⟨_, findSetup, _, findLength⟩ := find_prepare entry run equalDone different'
        have findCall := native_find_call entry run equalDone different'
        obtain ⟨found, childEvents, events, findDone, findPath, _, findBound, _, _, _, _⟩ :=
          native_find_completed entry run equalDone
        have before := ((((((native_frame entry).append (native_setup entry).1).append
          (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
        have upToFind := (before.append findSetup).append findCall |>.append findPath
        obtain ⟨finished, tail, native, result, rsp, rip, kept, frame, bound, rollback⟩ :=
          native_absent_reference_pointer entry run equalDone findDone rejected (different_of_equal_zero different) selection
        refine ⟨finished, _, upToFind.append native, rip, rsp, result, kept, frame, ?_, rollback⟩
        have endpointBound := Discv5.ENREndpoint.X86_64.expected_bound
          (Discv5.ENREndpoint.X86_64.fields (endpointCallState initial).mem
            (Discv5.ENREndpoint.X86_64.source (endpointCallState initial)))
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, setupLength, equalLength, findLength]
        omega

/-- Every fetched native prefix extends to the unique reference-pointer return. -/
theorem native_reference_prefix {g : Grants} {initial middle : Cpu} {events : List Access}
    (entry : Entry g initial enr)
    (path : Replay initial.rip (continuation initial) initial events middle) :
    ∃ finished suffix, Replay initial.rip (continuation initial) middle suffix finished ∧
      finished.rip = continuation initial ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      events.length + suffix.length ≤ 256970 := by
  obtain ⟨finished, all, full, rip, rsp, value, kept, frame, bound, _⟩ := native_reference_pointer entry
  obtain ⟨suffix, eq, rest⟩ := path.completion_suffix full rip
  refine ⟨finished, suffix, rest, rip, rsp, value, kept, frame, ?_⟩
  rw [eq, List.length_append] at bound
  exact bound

/-- Every actual terminating run has the proved return and frame, regardless
of which finite replay witness the caller presents. -/
theorem completed_reference_pointer {g : Grants} {initial finished : Cpu} {trace : List Access}
    (entry : Entry g initial enr)
    (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial) :
    finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ trace.length ≤ 256970 := by
  obtain ⟨canonical, expected, full, rip, rsp, value, kept, frame, bound, _⟩ := native_reference_pointer entry
  obtain ⟨same, sameTrace⟩ := path.completed_unique full returned rip
  subst finished
  subst trace
  exact ⟨value, rsp, kept, frame, bound⟩

theorem native_known_timer_reference {g : Grants} {initial : Cpu} {i : Nat}
    (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (selected : findIndex initial enr = some i) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.rip = continuation initial ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.regs.rax = decisionPointer initial (reference (view initial) (decodedRecord initial enr)) ∧
      Nonvolatile initial finished ∧
      finished.mem.readSize .q (stateBase initial+168#64) = initial.mem.readSize .q (stateBase initial+168#64) := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, _⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, equalDone, equalPath, _, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨_, findSetup, _, _⟩ := find_prepare entry run equalDone different'
  have findCall := native_find_call entry run equalDone different'
  obtain ⟨found, childEvents, events, findDone, findPath, _, _, _, _, _, _⟩ := native_find_completed entry run equalDone
  have before := ((((((native_frame entry).append (native_setup entry).1).append
    (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
  have upToFind := (before.append findSetup).append findCall |>.append findPath
  obtain ⟨finished, tail, native, value, rsp, rip, kept, timer⟩ :=
    native_known_timer_completed entry run equalDone findDone accepted selected
  refine ⟨finished, _, upToFind.append native, rip, rsp, ?_, kept, timer⟩
  change finished.regs.rax = (match reference (view initial) (decodedRecord initial enr) with
    | .omit => 0#64 | .retain j | .refresh j _ | .install j _ _ _ => slotAddress (view initial) j)
  rw [known_reference_pointer entry accepted (different_of_equal_zero different) selected]
  exact value

theorem native_known_refresh_payload {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (selected : findIndex initial enr = some i)
    (fresh : ((view initial).slots i).sequence.toNat < enr.seq.toNat)
    (admitted : fits (view initial) (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
      (((view initial).slots i).bucket.zeroExtend 64) (slotAddress (view initial) i) = true) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.regs.rax = slotAddress (view initial) i ∧ finished.rip = continuation initial ∧
      Discv5.Copy.X86_64.readBytes finished.mem (slotAddress (view initial) i + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      ∀ j < 448, finished.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
        refreshedByte initial enr (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 (slotAddress (view initial) i) j := by
  have result := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have present : found.regs.rax ≠ 0#64 := result ▸ find_slot_nonzero entry fit
  have incoming := known_incoming_sequence entry run equalDone done
  have previous := known_old_sequence entry run equalDone done selected
  have width : (BitVec.ofNat 64 enr.seq.toNat).toNat = enr.seq.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have newer : ¬(knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat := by
    rw [incoming, previous, width]
    omega
  obtain ⟨before, path, cursor, pathLength⟩ := refresh_prepare entry run equalDone done present newer
  have call := native_refresh_fits_call entry run equalDone done present newer
  obtain ⟨last, childTrace, nativeTrace, complete, native, _, nativeBound, _, _, _, _, _⟩ :=
    native_refresh_fits_completed entry run equalDone done accepted
  have correctness := refresh_reference_result entry run equalDone done accepted complete selected
  have allowed : last.regs.rax ≠ 0#64 := by
    rw [admitted] at correctness
    intro zero
    rw [zero] at correctness
    contradiction
  obtain ⟨finished, tail, finish, value, stack, rip, kept, frame, slotFrame, payload, tailLength, bytes⟩ :=
    refresh_copy_finish entry run equalDone done accepted complete selected allowed
  have ready : (refreshCopyReady initial last).regs.r12 = slotAddress (view initial) i := by
    have regs := refresh_return_nonvolatile entry run equalDone done accepted complete
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set, regs.1] using result
  refine ⟨finished, _, ((path.append call).append native).append finish, value.trans ready, rip, ?_, ?_⟩
  · simpa [ready] using payload
  · simpa [ready] using bytes

theorem completed_refresh_payload {g : Grants} {initial finished : Cpu} {trace : List Access} {i : Nat}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (selected : findIndex initial enr = some i)
    (fresh : ((view initial).slots i).sequence.toNat < enr.seq.toNat)
    (admitted : fits (view initial) (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
      (((view initial).slots i).bucket.zeroExtend 64) (slotAddress (view initial) i) = true) :
    Discv5.Copy.X86_64.readBytes finished.mem (slotAddress (view initial) i + 144#64) (recordLength initial) =
      Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      ∀ j < 448, finished.mem.read (slotAddress (view initial) i + BitVec.ofNat 64 j) =
        refreshedByte initial enr (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 (slotAddress (view initial) i) j := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, _⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, equalDone, equalPath, _, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨_, findSetup, _, _⟩ := find_prepare entry run equalDone different'
  have findCall := native_find_call entry run equalDone different'
  obtain ⟨found, childEvents, events, findDone, findPath, _, _, _, _, _, _⟩ := native_find_completed entry run equalDone
  have before := ((((((native_frame entry).append (native_setup entry).1).append
    (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
  have upToFind := (before.append findSetup).append findCall |>.append findPath
  obtain ⟨target, tail, native, value, rip, payload, bytes⟩ :=
    native_known_refresh_payload entry run equalDone findDone accepted selected fresh admitted
  have full := upToFind.append native
  have same := (path.completed_unique full returned rip).1
  rw [same]
  exact ⟨payload, bytes⟩

theorem native_known_retain_frame {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (selected : findIndex initial enr = some i)
    (retained : enr.seq.toNat ≤ ((view initial).slots i).sequence.toNat ∨
      fits (view initial) (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
        (((view initial).slots i).bucket.zeroExtend 64) (slotAddress (view initial) i) = false) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.regs.rax = slotAddress (view initial) i ∧ finished.rip = continuation initial ∧
      (∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p) := by
  have result := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have present : found.regs.rax ≠ 0#64 := result ▸ find_slot_nonzero entry fit
  have incoming := known_incoming_sequence entry run equalDone done
  have previous := known_old_sequence entry run equalDone done selected
  have width : (BitVec.ofNat 64 enr.seq.toNat).toNat = enr.seq.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  by_cases old : enr.seq.toNat ≤ ((view initial).slots i).sequence.toNat
  · have older : (knownLoaded initial found).regs.rcx.toNat ≤
        ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat := by
      rw [incoming, previous, width]; exact old
    obtain ⟨finished, trace, path, value, stack, rip, kept, frame, length⟩ :=
      known_retained_finish entry run equalDone done present older
    exact ⟨finished, trace, path, value.trans result, rip, frame⟩
  · have deniedReference := retained.resolve_left old
    have newer : ¬(knownLoaded initial found).regs.rcx.toNat ≤
        ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat := by
      rw [incoming, previous, width]; exact old
    obtain ⟨before, path, cursor, pathLength⟩ := refresh_prepare entry run equalDone done present newer
    have call := native_refresh_fits_call entry run equalDone done present newer
    obtain ⟨last, childTrace, nativeTrace, complete, native, _, nativeBound, _, _, _, _, _⟩ :=
      native_refresh_fits_completed entry run equalDone done accepted
    have correctness := refresh_reference_result entry run equalDone done accepted complete selected
    have denied : last.regs.rax = 0#64 := by
      rw [deniedReference] at correctness
      simpa only [bne_eq_false_iff_eq] using correctness
    obtain ⟨finished, tail, finish, value, stack, rip, kept, frame, tailLength⟩ :=
      refresh_denied_finish entry run equalDone done accepted complete denied
    exact ⟨finished, _, ((path.append call).append native).append finish, value.trans result, rip, frame⟩

theorem completed_known_retain_frame {g : Grants} {initial finished : Cpu} {trace : List Access} {i : Nat}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (selected : findIndex initial enr = some i)
    (retained : enr.seq.toNat ≤ ((view initial).slots i).sequence.toNat ∨
      fits (view initial) (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
        (((view initial).slots i).bucket.zeroExtend 64) (slotAddress (view initial) i) = false) :
    ∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, _⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, equalDone, equalPath, _, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨_, findSetup, _, _⟩ := find_prepare entry run equalDone different'
  have findCall := native_find_call entry run equalDone different'
  obtain ⟨found, childEvents, events, findDone, findPath, _, _, _, _, _, _⟩ := native_find_completed entry run equalDone
  have before := ((((((native_frame entry).append (native_setup entry).1).append
    (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
  have upToFind := (before.append findSetup).append findCall |>.append findPath
  obtain ⟨target, tail, native, value, rip, frame⟩ :=
    native_known_retain_frame entry run equalDone findDone accepted selected retained
  have full := upToFind.append native
  have same := (path.completed_unique full returned rip).1
  rw [same]
  exact frame

theorem select_free_metadata {s : Cpu} {bucket : Val} {ep : Discv5.ENREndpoint.Endpoint}
    {i : Nat} {kind bucketByte : BitVec 8} (choice : selectFree (view s) bucket ep = .install i kind bucketByte ep) :
    kind = (if (countView s bucket 1).count < 16 then 1 else 2) ∧ bucketByte = bucket.truncate 8 := by
  change (if (countView s bucket 1).count < 16 then
      (match (countView s bucket 1).free with
        | none => Decision.omit | some j => Decision.install j 1 (bucket.truncate 8) ep)
    else (match (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
      else (countView s bucket 2).oldest) with
      | none => Decision.omit | some j => Decision.install j 2 (bucket.truncate 8) ep)) =
        Decision.install i kind bucketByte ep at choice
  by_cases small : (countView s bucket 1).count < 16
  · simp only [small, if_pos] at choice ⊢
    cases h : (countView s bucket 1).free <;> simp only [h] at choice <;> cases choice <;> exact ⟨rfl,rfl⟩
  · simp only [small, if_false] at choice ⊢
    cases h : (if (countView s bucket 2).count < 10 then (countView s bucket 2).free
      else (countView s bucket 2).oldest) <;> simp only [h] at choice <;> cases choice <;> exact ⟨rfl,rfl⟩

theorem native_first_installed {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1)
    (small : counted.regs.rax.toNat < 16) (nonzero : counted.regs.rdx ≠ 0#64) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.regs.rax = counted.regs.rdx ∧ finished.rip = continuation initial ∧
      finished.mem.readSize .q (stateBase initial+168#64) =
        (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
          initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
        else initial.mem.readSize .q (stateBase initial+168#64)) ∧
      Discv5.Copy.X86_64.readBytes finished.mem (counted.regs.rdx + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      InstalledBytes initial finished enr counted.regs.rdx 1 (result.regs.rax.truncate 8) := by
  have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
  obtain ⟨before, path, cursor, slot, marker, selectLength⟩ := start.firstReady entry small
  have prior : ∀ p, AboveFrame initial p → (firstReady initial counted).mem.read p = child.mem.read p := by
    intro p hp
    exact first_ready_above entry run equalDone done bucketDone accepted fitsDone mem hp
  have facts := first_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem value nonzero
  have base := first_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete
  have source := first_ready_enr entry run equalDone done bucketDone accepted fitsDone complete
  have record := first_ready_record entry run equalDone done bucketDone accepted fitsDone complete
  obtain ⟨finished, tail, execution, resultValue, resultStack, rip, kept, frame, slotFrame, timer, payload, installBound, written⟩ :=
    native_install_completed entry run facts cursor base source record prior
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have bucketReg : (firstReady initial counted).regs.r13 = result.regs.rax := by
    simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
      Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using regs.2.1
  have bytes := written (fun _ => first_ready_scratch_byte entry run equalDone done bucketDone accepted fitsDone mem)
  refine ⟨finished, _, path.append execution, resultValue.trans slot, rip, timer, ?_, ?_⟩
  · simpa [slot] using payload
  · simpa only [InstalledBytes, slot, marker, bucketReg, BitVec.truncate] using bytes

theorem native_replacement_installed {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct st : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (alive : counted.ms = none)
    (mem : counted.mem = (countCallState initial last).mem)
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st)
    (pc : second.rip = sitePC initial.rip ⟨67, by decide⟩) (secondLive : second.ms = none)
    (secondSp : second.regs.rsp = initial.regs.rsp - 88#64) (secondMem : second.mem = (countSecondCallState initial counted).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues second = expectedCount initial result.regs.rax 2)
    (nonzero : (if second.regs.rax.toNat < 10 then second.regs.rdx else second.regs.rcx) ≠ 0#64) :
    ∃ finished path, Replay initial.rip (continuation initial) second path finished ∧
      finished.regs.rax = (if second.regs.rax.toNat < 10 then second.regs.rdx else second.regs.rcx) ∧
      finished.rip = continuation initial ∧
      finished.mem.readSize .q (stateBase initial+168#64) =
        (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
          initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
        else initial.mem.readSize .q (stateBase initial+168#64)) ∧
      Discv5.Copy.X86_64.readBytes finished.mem (finished.regs.rax + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      InstalledBytes initial finished enr finished.regs.rax 2 (result.regs.rax.truncate 8) := by
  have start := count_second_return_cursor entry run equalDone done bucketDone accepted fitsDone sp mem second pc secondLive secondMem
  obtain ⟨before, path, cursor, slot, marker, selectLength⟩ := start.replacementReady entry
  have prior : ∀ p, AboveFrame initial p → (replacementReady initial second).mem.read p = child.mem.read p := by
    intro p hp
    exact replacement_ready_above entry run equalDone done bucketDone accepted fitsDone sp mem secondMem hp
  have present : (replacementReady initial second).regs.r12 ≠ 0#64 := by rw [slot]; exact nonzero
  have facts := replacement_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    completeSecond secondSp secondLive secondMem value present
  have base := replacement_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
  have source := replacement_ready_enr entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
  have record := replacement_ready_record entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
  obtain ⟨finished, tail, execution, resultValue, resultStack, rip, kept, frame, slotFrame, timer, payload, installBound, written⟩ :=
    native_install_completed entry run facts cursor base source record prior
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have reg := congrArg (fun c : Cpu => c.regs.r13) abi.2.1
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have preserved : second.regs.r13 = result.regs.rax := by
    simpa [Discv5.Model.NodeCount.X86_64.protectedState, Discv5.Model.NodeCount.X86_64.keptRegs,
      countSecondCallState, countSecondArg3, countSecondArg2, countSecondArg1, fullBucketState,
      countCompared, countSaved, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q, regs.2.1] using reg
  have bucketReg : (replacementReady initial second).regs.r13 = result.regs.rax := by
    by_cases small : second.regs.rax.toNat < 10 <;>
      simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using preserved
  have bytes := written (fun _ => replacement_ready_scratch_byte entry run equalDone done bucketDone
    accepted fitsDone sp mem secondMem)
  refine ⟨finished, _, path.append execution, resultValue.trans slot, rip, timer, ?_, ?_⟩
  · simpa [resultValue] using payload
  · simpa only [InstalledBytes, resultValue, marker, bucketReg, BitVec.truncate] using bytes

theorem native_count_install_payload {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1)
    (nonzero : decisionPointer initial (selectFree (view initial) result.regs.rax
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) ≠ 0#64) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.rip = continuation initial ∧
      finished.mem.readSize .q (stateBase initial+168#64) =
        (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
          initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
        else initial.mem.readSize .q (stateBase initial+168#64)) ∧
      Discv5.Copy.X86_64.readBytes finished.mem (finished.regs.rax + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      InstalledBytes initial finished enr finished.regs.rax
        (if (countView initial result.regs.rax 1).count < 16 then 1 else 2) (result.regs.rax.truncate 8) := by
  have values := expected_count_values value
  by_cases small : counted.regs.rax.toNat < 16
  · have small' : (countView initial result.regs.rax 1).count < 16 := by rw [← values.1]; exact small
    have present : counted.regs.rdx ≠ 0#64 := by
      rw [select_free_pointer, if_pos small', ← values.2.1] at nonzero
      exact nonzero
    obtain ⟨finished, path, native, resultValue, rip, timer, payload, bytes⟩ :=
      native_first_installed entry run equalDone done bucketDone accepted fitsDone complete pc alive sp mem value small present
    refine ⟨finished, path, native, rip, timer, ?_, ?_⟩
    · simpa [resultValue] using payload
    · simpa only [if_pos small', resultValue] using bytes
  · have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
    obtain ⟨before, prep, cursor, prepLength⟩ := start.countSecondPrepare entry small
    have call := cursor.nativeSecondCountCall entry
    obtain ⟨second, st, completeSecond, childBound, valueSecond, pcSecond, aliveSecond, spSecond, memSecond⟩ :=
      count_second_completed entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    have pcEntry := (count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.2.1
    have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
        (countSecondCallState initial counted) st second := by rw [← pcEntry]; exact completeSecond.1
    obtain ⟨steps, native, liftLength⟩ := inline_count entry child
    have ref := valueSecond.trans (count_second_result entry run equalDone done bucketDone accepted fitsDone complete sp alive mem)
    have secondValues := expected_count_values ref
    have large : ¬(countView initial result.regs.rax 1).count < 16 := by rw [← values.1]; exact small
    have present : (if second.regs.rax.toNat < 10 then second.regs.rdx else second.regs.rcx) ≠ 0#64 := by
      rw [select_free_pointer, if_neg large, ← secondValues.1, ← secondValues.2.1, ← secondValues.2.2] at nonzero
      exact nonzero
    obtain ⟨finished, tail, finish, resultValue, rip, timer, payload, bytes⟩ :=
      native_replacement_installed entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
        completeSecond pcSecond aliveSecond spSecond memSecond ref present
    exact ⟨finished, _, ((prep.append call).append native).append finish, rip, timer, payload, by simpa only [if_neg large] using bytes⟩

theorem native_absent_install_payload {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat} {kind bucketByte : BitVec 8}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : (view initial).localId ≠ (decodedRecord initial enr).id)
    (absent : findIndex initial enr = none)
    (installed : reference (view initial) (decodedRecord initial enr) = .install i kind bucketByte
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) :
    ∃ finished path, Replay initial.rip (continuation initial) found path finished ∧
      finished.rip = continuation initial ∧
      finished.mem.readSize .q (stateBase initial+168#64) =
        (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
          initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
        else initial.mem.readSize .q (stateBase initial+168#64)) ∧
      Discv5.Copy.X86_64.readBytes finished.mem (finished.regs.rax + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      InstalledBytes initial finished enr finished.regs.rax kind bucketByte := by
  obtain ⟨before, prep, cursor, prepLength⟩ := bucket_prepare entry run equalDone done absent
  have call := native_bucket_call entry run equalDone done absent
  obtain ⟨bucket, childTrace, steps, bucketDone, nativeBucket, _, bucketBound, _, _, _, _, _⟩ :=
    native_bucket_completed entry run equalDone done
  obtain ⟨setup, prepFits, fitCursor, fitsPrepLength⟩ := fits_prepare entry run equalDone done bucketDone
  have callFits := native_fits_call entry run equalDone done bucketDone
  obtain ⟨last, fitTrace, nativeTrace, fitsDone, nativeFits, _, fitsBound, _, _, _, _, _⟩ :=
    native_fits_completed entry run equalDone done bucketDone accepted
  have ref := reference_absent entry accepted different absent
  have fitsValue := fits_result_reference entry run equalDone done bucketDone accepted fitsDone
  have bucketValue := X86_64.discv5_bucket.equal.reference (bucketAuthority g) _ _ _
    (bucket_entry entry run equalDone done) bucketDone
  rw [bucket_reference_original entry run equalDone done] at bucketValue
  rw [← fitsValue, ← bucketValue] at ref
  have allowed : last.regs.rax ≠ 0#64 := by
    intro zero
    rw [zero] at ref
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at ref
    have bad := installed.symm.trans ref
    cases bad
  have choice : selectFree (view initial) bucket.regs.rax
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 =
      .install i kind bucketByte
        (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 := by
    rw [installed] at ref
    simp only [bne_iff_ne, if_pos allowed] at ref
    exact ref.symm
  have fit : i < 442 := selected_in_range choice
  have nonzero : decisionPointer initial (selectFree (view initial) bucket.regs.rax
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) ≠ 0#64 := by
    rw [choice]
    exact find_slot_nonzero entry fit
  obtain ⟨setupCount, countPrep, countCursor, countPrepLength⟩ := count_prepare entry run equalDone done bucketDone accepted fitsDone allowed
  have countCall := native_count_call entry run equalDone done bucketDone accepted fitsDone allowed
  obtain ⟨counted, ct, complete, childBound, value, pc, alive, sp, mem⟩ := count_completed entry run equalDone done bucketDone accepted fitsDone
  have pcEntry := (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.2
  have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
      (countCallState initial last) ct counted := by rw [← pcEntry]; exact complete.1
  obtain ⟨steps, native, liftLength⟩ := inline_count entry child
  have countRef := value.trans (count_result entry run equalDone done bucketDone accepted fitsDone)
  obtain ⟨finished, tail, finish, rip, timer, payload, bytes⟩ :=
    native_count_install_payload entry run equalDone done bucketDone accepted fitsDone complete pc alive sp mem countRef nonzero
  refine ⟨finished, _, (((((((prep.append call).append nativeBucket).append prepFits).append callFits).append nativeFits).append countPrep).append countCall).append native |>.append finish, rip, timer, payload, ?_⟩
  rw [(select_free_metadata choice).1, (select_free_metadata choice).2]
  exact bytes

theorem completed_install_payload {g : Grants} {initial finished : Cpu} {trace : List Access} {i : Nat} {kind bucketByte : BitVec 8}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (absent : findIndex initial enr = none)
    (installed : reference (view initial) (decodedRecord initial enr) = .install i kind bucketByte
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) :
    finished.mem.readSize .q (stateBase initial+168#64) =
      (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
        initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
      else initial.mem.readSize .q (stateBase initial+168#64)) ∧
    Discv5.Copy.X86_64.readBytes finished.mem (slotAddress (view initial) i + 144#64) (recordLength initial) =
      Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      InstalledBytes initial finished enr (slotAddress (view initial) i) kind bucketByte := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, _⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, equalDone, equalPath, _, semantic, _, _⟩ := equal_completed entry run
  have different' : final.regs.rax = 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact different
  obtain ⟨_, findSetup, _, _⟩ := find_prepare entry run equalDone different'
  have findCall := native_find_call entry run equalDone different'
  obtain ⟨found, childEvents, events, findDone, findPath, _, _, _, _, _, _⟩ := native_find_completed entry run equalDone
  have before := ((((((native_frame entry).append (native_setup entry).1).append
    (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
  have upToFind := (before.append findSetup).append findCall |>.append findPath
  obtain ⟨target, tail, native, rip, timer, payload, bytes⟩ :=
    native_absent_install_payload entry run equalDone findDone accepted (different_of_equal_zero different) absent installed
  have full := upToFind.append native
  have same := (path.completed_unique full returned rip).1
  rw [same]
  have result := (completed_reference_pointer entry full rip).1
  rw [installed] at result
  refine ⟨timer, ?_, ?_⟩
  · simpa [result] using payload
  · simpa [result] using bytes

theorem completed_known_timer {g : Grants} {initial finished : Cpu} {trace : List Access} {i : Nat}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (different : Discv5.Reference.byteEqual
      (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
      (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64)
    (selected : findIndex initial enr = some i) :
    finished.mem.readSize .q (stateBase initial+168#64) = initial.mem.readSize .q (stateBase initial+168#64) := by
  obtain ⟨target, events, full, rip, rsp, value, kept, timer⟩ := native_known_timer_reference entry accepted different selected
  have same := (path.completed_unique full returned rip).1
  rw [same]
  exact timer

/-- Every completed zero return preserves memory outside the private frame. -/
theorem completed_rollback {g : Grants} {initial finished : Cpu} {trace : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial) : Rollback initial finished := by
  obtain ⟨target, events, full, rip, _, _, _, _, _, rollback⟩ := native_reference_pointer entry
  rw [(path.completed_unique full returned rip).1]
  exact rollback

/-- Reference omissions and retained records preserve every non-frame byte. -/
theorem completed_unchanged {g : Grants} {initial finished : Cpu} {trace : List Access}
    (entry : Entry g initial enr) (path : Replay initial.rip (continuation initial) initial trace finished)
    (returned : finished.rip = continuation initial)
    (decision : reference (view initial) (decodedRecord initial enr) = .omit ∨
      ∃ i, reference (view initial) (decodedRecord initial enr) = .retain i) :
    ∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p := by
  rcases decision with omitted | ⟨i, retained⟩
  · apply completed_rollback entry path returned
    have value := (completed_reference_pointer entry path returned).1
    rw [omitted] at value
    exact value
  · have accepted : (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64 := by
      intro reject
      rw [rejected_reference entry reject] at retained
      cases retained
    have different : Discv5.Reference.byteEqual
        (fun j => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 j))
        (fun j => initial.mem.read (enrBase initial + BitVec.ofNat 64 j)) 32 = 0#64 := by
      apply Classical.byContradiction
      intro same
      rw [self_reference entry same] at retained
      cases retained
    cases selected : findIndex initial enr with
    | none =>
      rw [reference_absent entry accepted (different_of_equal_zero different) selected] at retained
      split at retained
      · let bucket := BitVec.ofNat 64 (Discv5.Bucket.reference (view initial).localId (decodedRecord initial enr).id)
        let ep := (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
        change (if (countView initial bucket 1).count < 16 then
          (match (countView initial bucket 1).free with
            | none => Decision.omit | some k => Decision.install k 1 (bucket.truncate 8) ep)
          else (match (if (countView initial bucket 2).count < 10 then (countView initial bucket 2).free
            else (countView initial bucket 2).oldest) with
            | none => Decision.omit | some k => Decision.install k 2 (bucket.truncate 8) ep)) = Decision.retain i at retained
        split at retained <;> split at retained <;> cases retained
      · cases retained
    | some j =>
      rw [reference_known entry accepted (different_of_equal_zero different) selected] at retained
      split at retained
      · cases retained
      · rename_i denied
        apply completed_known_retain_frame entry path returned accepted different selected
        by_cases stale : enr.seq.toNat ≤ ((view initial).slots j).sequence.toNat
        · exact Or.inl stale
        · right
          have fresh : ((view initial).slots j).sequence.toNat < enr.seq.toNat := by omega
          simpa [fresh] using denied

end Discv5.NodeAdd.X86_64
