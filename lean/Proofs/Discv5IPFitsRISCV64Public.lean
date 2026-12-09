import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64Concurrency
import Proofs.Discv5IPFitsRISCV64Disclosure

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement observe view)

/-- Public control flow, pointers, policy and inspected table contents. -/
theorem PublicEq.stack {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) : Discv5.IPFits.RISCV64.stack a = Discv5.IPFits.RISCV64.stack b := by
  unfold Discv5.IPFits.RISCV64.stack
  rw [same.stackPointer]

theorem PublicEq.slotBase {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i : Nat) : Discv5.IPFits.RISCV64.slotBase p a i = Discv5.IPFits.RISCV64.slotBase q b i := by
  unfold Discv5.IPFits.RISCV64.slotBase tableBase
  rw [same.state]

theorem public_entry_trace {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) :
    [observed a baseA (siteAt 0)] ++ spillTrace p a baseA 13 (by decide) =
      [observed b baseB (siteAt 0)] ++ spillTrace q b baseB 13 (by decide) := by
  have baseEq := same.code
  subst baseB
  have initial : observed a baseA (siteAt 0) = observed b baseA (siteAt 0) := by
    simp [observed, effectiveAddress, siteAt, sites, observe]
  rw [initial]
  congr 1
  unfold spillTrace
  apply List.map_congr_left
  intro i member
  have fit : i.val < 13 := i.isLt
  have op := (spill_opcode i.val fit ⟨i.val + 1, by omega⟩ rfl).2.2
  unfold observed effectiveAddress
  rw [op]
  simp [datum, push_sp, same.stack]

theorem public_exit_trace {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) : exitTrace a baseA = exitTrace b baseB := by
  have baseEq := same.code
  subst baseB
  simp only [exitTrace, restoreTrace, slotAddress, same.stack]

theorem public_result_eq {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) : result p a = result q b :=
  public_result same.toPublicInputs

theorem disabled_policy_path_exact_trace {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (limitsZero :
      mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t, BodyReplay base (returnPC initial) s
      ([callerEvent base 19, callerEvent base 20, callerEvent base 21,
        callerEvent base 22 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64),
        callerEvent base 23, callerEvent base 24, callerEvent base 25,
        callerEvent base 26 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64),
        callerEvent base 27, callerEvent base 28, callerEvent base 93] ++ exitTrace initial base) t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  obtain ⟨u, runU, curU, ptrU, stateU, _⟩ := policy_address_exact entry cursor state
  let v := advanceData u (sitePC base 23) .x5 a
  have stepV : BodyReplay base (returnPC initial) u [callerEvent base 22 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64)] v ∧ Cursor p initial base 23 v :=
    read_policy_first entry curU ptrU
  have stateV : v.regs.get? .x25 = some (stateBase p initial) :=
    written_read _ _ (by decide) (by decide) (by decide) stateU
  have firstV : v.regs.get? .x5 = some a := written_value _ _ (by decide)
  obtain ⟨w, runW, curW, ptrW, firstW, _⟩ := policy_second_address_exact entry stepV.2 stateV
  let x := advanceData w (sitePC base 27) .x6 b
  have stepX : BodyReplay base (returnPC initial) w [callerEvent base 26 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64)] x ∧ Cursor p initial base 27 x :=
    read_policy_second entry curW ptrW
  have firstX : x.regs.get? .x5 = some a :=
    written_read _ _ (by decide) (by decide) (by decide) (firstW.trans firstV)
  have secondX : x.regs.get? .x6 = some b := written_value _ _ (by decide)
  let y := advanceData x (sitePC base 28) .x5 (a ||| b)
  have stepY := combine_limits entry stepX.2 a b firstX secondX
  have combined : y.regs.get? .x5 = some (a ||| b) := written_value _ _ (by decide)
  have gate := policy_gate entry stepY.2 (a ||| b) combined
  have zero : a ||| b = 0#64 := limitsZero
  simp only [zero, if_true] at gate
  rw [zero] at stepY
  obtain ⟨t, runZ, frame, pc, result, sp, saved⟩ := disabled_exit_exact entry gate.2
  refine ⟨t, ?_, frame, pc, result, sp, saved⟩
  simpa only [List.cons_append, List.nil_append] using
    runU.append (stepV.1.append (runW.append (stepX.1.append (stepY.1.append (gate.1.append runZ)))))


def disabledBodyTrace (p : Placement) (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [callerEvent base 14, callerEvent base 15, callerEvent base 16, callerEvent base 17,
   callerEvent base 18 (context s), callerEvent base 19, callerEvent base 20, callerEvent base 21,
   callerEvent base 22 ((policyLoan p s).base + (0 : BitVec 12).signExtend 64),
   callerEvent base 23, callerEvent base 24, callerEvent base 25,
   callerEvent base 26 ((stateBase p s + 0x810#64) + (0 : BitVec 12).signExtend 64),
   callerEvent base 27, callerEvent base 28, callerEvent base 93] ++ exitTrace s base

def disabledFullTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  ([observed s base (siteAt 0)] ++ spillTrace p s base 13 (by decide) ++ disabledBodyTrace p s base).map Event.caller

theorem disabled_full_run {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (limitsZero :
      mappedBytes (view p s) ((policyLoan p s).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p s) ((stateBase p s + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t, Replay base (returnPC s) s (disabledFullTrace p s base) t ∧ t.regs.get? .PC = some (returnPC s) := by
  obtain ⟨u, run, cursor, ctx, candidate, wanted, excluded⟩ := save_arguments_exact entry
  let v := advanceData u (sitePC base 19) .x25 (stateBase p s)
  have load := read_context entry cursor ctx
  have stateV : v.regs.get? .x25 = some (stateBase p s) := written_value _ _ (by decide)
  obtain ⟨t, rest, frame, pc, result, sp, saved⟩ := disabled_policy_path_exact_trace entry load.2 stateV limitsZero
  refine ⟨t, ?_, pc⟩
  simpa [disabledFullTrace, disabledBodyTrace, List.map_append, List.append_assoc] using
    (entry_path entry).toReplay.append (run.toReplay.append (load.1.toReplay.append rest.toReplay))

theorem public_disabled_trace {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) : disabledFullTrace p a baseA = disabledFullTrace q b baseB := by
  have code := same.code
  subst baseB
  have prologue := public_entry_trace same
  have exit := public_exit_trace same
  have stackEq := same.stack
  have contextEq := same.context
  have stateEq := same.state
  simp only [disabledFullTrace, List.map_append]
  congr 1
  · exact congrArg (List.map Event.caller) prologue
  · simp only [disabledBodyTrace, List.map_append]
    congr 1
    · simp [contextEq, policyLoan, stateEq]
    · exact congrArg (List.map Event.caller) exit

theorem completed_public_disabled_trace {p q : Placement} {a b af bf : Machine} {baseA baseB : Address} {ta tb : List Event}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (zeroA : mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (ra : Replay baseA (returnPC a) a ta af) (rb : Replay baseB (returnPC b) b tb bf)
    (ca : af.regs.get? .PC = some (returnPC a)) (cb : bf.regs.get? .PC = some (returnPC b)) : ta = tb := by
  have policyZero : (policy p a).bucketLimit ||| (policy p a).tableLimit = 0#64 := by
    simpa [policy, policyLoan] using zeroA
  rw [same.policy] at policyZero
  have zeroB : mappedBytes (view q b) ((policyLoan q b).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view q b) ((stateBase q b + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 := by
    simpa [policy, policyLoan] using policyZero
  obtain ⟨fa, runA, retA⟩ := disabled_full_run ea zeroA
  obtain ⟨fb, runB, retB⟩ := disabled_full_run eb zeroB
  have traceA := (ra.unique ea runA ca retA).2
  have traceB := (rb.unique eb runB cb retB).2
  exact traceA.trans ((public_disabled_trace same).trans traceB.symm)

theorem lan_endpoint_stable {p : Placement} {initial u : Machine} {base endpoint : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (span : ∀ i < 24, InputData p initial (endpoint + 8#64 + BitVec.ofNat 64 i)) :
    Discv5.IPLAN.RISCV64.family (view p u) endpoint = Discv5.IPLAN.RISCV64.family (view p initial) endpoint ∧
    Discv5.IPLAN.RISCV64.address (view p u) endpoint = Discv5.IPLAN.RISCV64.address (view p initial) endpoint := by
  have word (offset : Nat) (bound : offset + 8 ≤ 24) :
      mappedBytes (view p u) (endpoint + 8#64 + BitVec.ofNat 64 offset) 8 =
        mappedBytes (view p initial) (endpoint + 8#64 + BitVec.ofNat 64 offset) 8 := by
    apply mapped_congr
    intro i hi
    apply input_unchanged entry frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact span (offset + i) (by omega)
  have a := word 0 (by decide)
  have b := word 8 (by decide)
  have c := word 16 (by decide)
  simp only [BitVec.add_zero] at a
  have e16 : endpoint + 8#64 + BitVec.ofNat 64 8 = endpoint + 16#64 := by simp [BitVec.add_assoc]
  have e24 : endpoint + 8#64 + BitVec.ofNat 64 16 = endpoint + 24#64 := by simp [BitVec.add_assoc]
  rw [e16] at b
  rw [e24] at c
  simp only [Discv5.IPLAN.RISCV64.family, Discv5.IPLAN.RISCV64.address, a, b, c, and_self]


theorem candidate_lan_public_eq {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 35 sa) (cb : Cursor q b baseB 35 sb)
    (pa : sa.regs.get? .x10 = some (candidateBase a)) (pb : sb.regs.get? .x10 = some (candidateBase b)) :
    Discv5.IPLAN.RISCV64.PublicEq (enterLAN sa baseA) (enterLAN sb baseB)
      (lanPlacement p (enterLAN sa baseA)) (lanPlacement q (enterLAN sb baseB)) := by
  have code := same.code
  subst baseB
  have callA := invoke_candidate_lan ea ca
  have callB := invoke_candidate_lan eb cb
  have argA : (enterLAN sa baseA).regs.get? .x10 = some (candidateBase a) :=
    written_read _ _ (by decide) (by decide) (by decide) pa
  have argB : (enterLAN sb baseA).regs.get? .x10 = some (candidateBase b) :=
    written_read _ _ (by decide) (by decide) (by decide) pb
  have spanA : ∀ i < 24, InputData p a (candidateBase a + 8#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have h := address_span (candidate_loan_valid ea) (off := 0) (width := 24) (by change 0 + 24 ≤ 24; decide) i hi
    exact .inr (.inl (by simpa [candidateLoan] using h))
  have spanB : ∀ i < 24, InputData q b (candidateBase b + 8#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have h := address_span (candidate_loan_valid eb) (off := 0) (width := 24) (by change 0 + 24 ≤ 24; decide) i hi
    exact .inr (.inl (by simpa [candidateLoan] using h))
  have stableA := lan_endpoint_stable ea callA.2.1 spanA
  have stableB := lan_endpoint_stable eb callB.2.1 spanB
  have familyEq := congrArg Discv5.IPFits.Endpoint.family same.candidate
  have addressEq := congrArg Discv5.IPFits.Endpoint.address same.candidate
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Discv5.IPLAN.RISCV64.pc, callA.2.2.1, callB.2.2.1, same.code]
  · simp [Discv5.IPLAN.RISCV64.link, callA.2.2.2.1, callB.2.2.2.1, same.code]
  · unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    exact same.candidatePointer
  · change Discv5.IPLAN.RISCV64.family (view p (enterLAN sa baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterLAN sa baseA)) =
      Discv5.IPLAN.RISCV64.family (view q (enterLAN sb baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterLAN sb baseA))
    unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    simp only [Option.getD_some, stableA.1, stableB.1]
    exact familyEq
  · change Discv5.IPLAN.RISCV64.address (view p (enterLAN sa baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterLAN sa baseA)) =
      Discv5.IPLAN.RISCV64.address (view q (enterLAN sb baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterLAN sb baseA))
    unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    simp only [Option.getD_some, stableA.2, stableB.2]
    exact addressEq

theorem candidate_lan_public_trace {p q : Placement} {a b sa sb fa fb : Machine} {baseA baseB : Address}
    {ta tb : List Discv5.IPLAN.RISCV64.Observation}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 35 sa) (cb : Cursor q b baseB 35 sb)
    (pa : sa.regs.get? .x10 = some (candidateBase a)) (pb : sb.regs.get? .x10 = some (candidateBase b))
    (ra : Discv5.IPLAN.RISCV64.Completed (enterLAN sa baseA) fa ta)
    (rb : Discv5.IPLAN.RISCV64.Completed (enterLAN sb baseB) fb tb) : ta = tb := by
  exact (RISCV64.discv5_ip_lan.equal.publicTrace _ _ _ _ _ _ _ _
    (candidate_lan_entry ea ca pa) (candidate_lan_entry eb cb pb)
    (candidate_lan_public_eq ea eb same ca cb pa pb) ra rb).1

theorem slot_lan_public_eq {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots)
    (ca : Cursor p a baseA 71 sa) (cb : Cursor q b baseB 71 sb)
    (pa : sa.regs.get? .x10 = some (slotBase p a i + 72#64)) (pb : sb.regs.get? .x10 = some (slotBase q b i + 72#64)) :
    Discv5.IPLAN.RISCV64.PublicEq (enterSlotLAN sa baseA) (enterSlotLAN sb baseB)
      (lanPlacement p (enterSlotLAN sa baseA)) (lanPlacement q (enterSlotLAN sb baseB)) := by
  have code := same.code
  subst baseB
  have callA := invoke_slot_lan ea ca
  have callB := invoke_slot_lan eb cb
  have argA : (enterSlotLAN sa baseA).regs.get? .x10 = some (slotBase p a i + 72#64) :=
    written_read _ _ (by decide) (by decide) (by decide) pa
  have argB : (enterSlotLAN sb baseA).regs.get? .x10 = some (slotBase q b i + 72#64) :=
    written_read _ _ (by decide) (by decide) (by decide) pb
  have spanA : ∀ j < 24, InputData p a ((slotBase p a i + 72#64) + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa only [BitVec.add_assoc, show (72#64 + 8#64) = 80#64 from rfl] using slot_input ea i 80 24 within (by decide) j hj
  have spanB : ∀ j < 24, InputData q b ((slotBase q b i + 72#64) + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa only [BitVec.add_assoc, show (72#64 + 8#64) = 80#64 from rfl] using slot_input eb i 80 24 within (by decide) j hj
  have stableA := lan_endpoint_stable ea callA.2.1 spanA
  have stableB := lan_endpoint_stable eb callB.2.1 spanB
  have familyEq := congrArg Discv5.IPFits.Endpoint.family (congrArg Slot.endpoint (same.slot i within))
  have addressEq := congrArg Discv5.IPFits.Endpoint.address (congrArg Slot.endpoint (same.slot i within))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Discv5.IPLAN.RISCV64.pc, callA.2.2.1, callB.2.2.1, same.code]
  · simp [Discv5.IPLAN.RISCV64.link, callA.2.2.2.1, callB.2.2.2.1, same.code]
  · unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    exact by rw [same.slotBase i]
  · change Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN sa baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN sa baseA)) =
      Discv5.IPLAN.RISCV64.family (view q (enterSlotLAN sb baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN sb baseA))
    unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    simp only [Option.getD_some, stableA.1, stableB.1]
    exact familyEq
  · change Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN sa baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN sa baseA)) =
      Discv5.IPLAN.RISCV64.address (view q (enterSlotLAN sb baseA)) (Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN sb baseA))
    unfold Discv5.IPLAN.RISCV64.endpoint
    rw [argA, argB]
    simp only [Option.getD_some, stableA.2, stableB.2]
    exact addressEq


theorem slot_lan_public_trace {p q : Placement} {a b sa sb fa fb : Machine} {baseA baseB : Address}
    {ta tb : List Discv5.IPLAN.RISCV64.Observation}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (ca : Cursor p a baseA 71 sa) (cb : Cursor q b baseB 71 sb)
    (pa : sa.regs.get? .x10 = some (slotBase p a i + 72#64)) (pb : sb.regs.get? .x10 = some (slotBase q b i + 72#64))
    (familyA : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8)
    (familyB : mappedBytes (view q b) (slotBase q b i + 80#64) 8 = mappedBytes (view q b) (candidateBase b + 8#64) 8)
    (ra : Discv5.IPLAN.RISCV64.Completed (enterSlotLAN sa baseA) fa ta)
    (rb : Discv5.IPLAN.RISCV64.Completed (enterSlotLAN sb baseB) fb tb) : ta = tb := by
  exact (RISCV64.discv5_ip_lan.equal.publicTrace _ _ _ _ _ _ _ _
    (slot_lan_entry ea ca i within pa familyA) (slot_lan_entry eb cb i within pb familyB)
    (slot_lan_public_eq ea eb same i within ca cb pa pb) ra rb).1

theorem prefix_child_public_eq {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (plen : Address) (ca : Cursor p a baseA 63 sa) (cb : Cursor q b baseB 63 sb)
    (la : sa.regs.get? .x10 = some (slotBase p a i + 88#64)) (lb : sb.regs.get? .x10 = some (slotBase q b i + 88#64))
    (ra : sa.regs.get? .x11 = some (candidateBase a + 16#64)) (rb : sb.regs.get? .x11 = some (candidateBase b + 16#64))
    (na : sa.regs.get? .x12 = some plen) (nb : sb.regs.get? .x12 = some plen) :
    Discv5.Requirements.PrefixEqual.RISCV64.PublicEq (enterPrefix sa baseA) (enterPrefix sb baseB) := by
  have code := same.code
  subst baseB
  have callA := invoke_prefix ea ca
  have callB := invoke_prefix eb cb
  have lA : (enterPrefix sa baseA).regs.get? .x10 = some (slotBase p a i + 88#64) := written_read _ _ (by decide : Register.x10 ≠ .PC) (by decide : Register.x10 ≠ .nextPC) (by decide : Register.x10 ≠ .x1) la
  have lB : (enterPrefix sb baseA).regs.get? .x10 = some (slotBase q b i + 88#64) := written_read _ _ (by decide : Register.x10 ≠ .PC) (by decide : Register.x10 ≠ .nextPC) (by decide : Register.x10 ≠ .x1) lb
  have rA : (enterPrefix sa baseA).regs.get? .x11 = some (candidateBase a + 16#64) := written_read _ _ (by decide : Register.x11 ≠ .PC) (by decide : Register.x11 ≠ .nextPC) (by decide : Register.x11 ≠ .x1) ra
  have rB : (enterPrefix sb baseA).regs.get? .x11 = some (candidateBase b + 16#64) := written_read _ _ (by decide : Register.x11 ≠ .PC) (by decide : Register.x11 ≠ .nextPC) (by decide : Register.x11 ≠ .x1) rb
  have nA : (enterPrefix sa baseA).regs.get? .x12 = some (plen) := written_read _ _ (by decide : Register.x12 ≠ .PC) (by decide : Register.x12 ≠ .nextPC) (by decide : Register.x12 ≠ .x1) na
  have nB : (enterPrefix sb baseA).regs.get? .x12 = some (plen) := written_read _ _ (by decide : Register.x12 ≠ .PC) (by decide : Register.x12 ≠ .nextPC) (by decide : Register.x12 ≠ .x1) nb
  unfold Discv5.Requirements.PrefixEqual.RISCV64.PublicEq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Discv5.Model.PrefixEqual.RISCV64.pc, callA.2.2.1, callB.2.2.1]
  · simp only [Discv5.Model.PrefixEqual.RISCV64.left, lA, lB, Option.getD_some, same.slotBase]
  · simp only [Discv5.Model.PrefixEqual.RISCV64.right, rA, rB, Option.getD_some, same.candidatePointer]
  · simp only [Discv5.Requirements.PrefixEqual.RISCV64.bits, Discv5.Model.PrefixEqual.RISCV64.remaining, nA, nB, Option.getD_some]
  · simp [Discv5.Model.PrefixEqual.RISCV64.link, callA.2.2.2.1, callB.2.2.2.1]

theorem prefix_child_public_trace {p q : Placement} {a b sa sb fa fb : Machine} {baseA baseB : Address}
    {ta tb : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (ca : Cursor p a baseA 63 sa) (cb : Cursor q b baseB 63 sb)
    (la : sa.regs.get? .x10 = some (slotBase p a i + 88#64)) (lb : sb.regs.get? .x10 = some (slotBase q b i + 88#64))
    (ra : sa.regs.get? .x11 = some (candidateBase a + 16#64)) (rb : sb.regs.get? .x11 = some (candidateBase b + 16#64))
    (na : sa.regs.get? .x12 = some plen) (nb : sb.regs.get? .x12 = some plen)
    (runA : Discv5.Requirements.PrefixEqual.RISCV64.Completed (enterPrefix sa baseA) fa ta)
    (runB : Discv5.Requirements.PrefixEqual.RISCV64.Completed (enterPrefix sb baseB) fb tb) : ta = tb := by
  exact RISCV64.discv5_prefix_equal.equal.publicTrace _ _ _ _ _ _ _ _
    (prefix_child_entry ea ca i within plen bits la ra na) (prefix_child_entry eb cb i within plen bits lb rb nb)
    (prefix_child_public_eq ea eb same i plen ca cb la lb ra rb na nb) runA runB

theorem public_scan_step {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i : Nat) (within : i < slots)
    (excluded bucket total bucketCount : Address) :
    scanWordStep p a excluded bucket i total bucketCount = scanWordStep q b excluded bucket i total bucketCount := by
  simp only [scanWordStep, same.policy, same.candidate, same.slot i within]

theorem public_scan_words {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i n : Nat) (within : i + n ≤ slots)
    (excluded bucket total bucketCount : Address) :
    scanWords p a excluded bucket i n total bucketCount = scanWords q b excluded bucket i n total bucketCount := by
  induction n generalizing i total bucketCount with
  | zero => rfl
  | succ n ih =>
    simp only [scanWords]
    have step := public_scan_step same i (by omega) excluded bucket total bucketCount
    rw [step]
    exact ih (i + 1) (by omega) _ _

theorem public_slot_active_zero {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i : Nat) (within : i < slots) :
    (view p a).byteAt (slotBase p a i + 104#64) = 0#8 ↔
      (view q b).byteAt (slotBase q b i + 104#64) = 0#8 := by
  have active := congrArg Slot.active (same.slot i within)
  change ((view p a).byteAt (slotBase p a i + 104#64) != 0#8) =
    ((view q b).byteAt (slotBase q b i + 104#64) != 0#8) at active
  by_cases left : (view p a).byteAt (slotBase p a i + 104#64) = 0#8 <;>
    by_cases right : (view q b).byteAt (slotBase q b i + 104#64) = 0#8 <;>
    simp_all

theorem public_inactive_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (count : Address)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count)
    (inactive : (view p a).byteAt (slotBase p a i + 104#64) = 0#8) :
    ∃ ta tb trace, Replay baseA (returnPC a) sa trace ta ∧ Replay baseB (returnPC b) sb trace tb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) ta ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) tb ∧
      ta.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ tb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      ta.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      tb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → ta.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → tb.regs.get? r = sb.regs.get? r) := by
  have inactiveB := (public_slot_active_zero same i within).mp inactive
  obtain ⟨ta, runA, curA, ptrA, countA, keptA⟩ := inactive_slot_round_exact ea ca i within count pa na inactive
  obtain ⟨tb, runB, curB, ptrB, countB, keptB⟩ := inactive_slot_round_exact eb cb i within count pb nb inactiveB
  refine ⟨ta, tb, _, runA.toReplay, ?_, curA, curB, ptrA, ptrB, countA, countB, ?_, ?_⟩
  · simpa only [same.code, same.slotBase] using runB.toReplay
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact keptA r pc next x5 h20 h21
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact keptB r pc next x5 h20 h21


theorem public_excluded_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (count : Address)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some (slotBase p a i)) (xb : sb.regs.get? .x19 = some (slotBase q b i))
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count)
    (active : (view p a).byteAt (slotBase p a i + 104#64) ≠ 0#8) :
    ∃ ta tb trace, Replay baseA (returnPC a) sa trace ta ∧ Replay baseB (returnPC b) sb trace tb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) ta ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) tb ∧
      ta.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ tb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      ta.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      tb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → ta.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → tb.regs.get? r = sb.regs.get? r) := by
  have activeB : (view q b).byteAt (slotBase q b i + 104#64) ≠ 0#8 := by
    intro zero
    exact active ((public_slot_active_zero same i within).mpr zero)
  obtain ⟨ta, runA, curA, ptrA, countA, keptA⟩ := excluded_slot_round_exact ea ca i within count pa xa na active
  obtain ⟨tb, runB, curB, ptrB, countB, keptB⟩ := excluded_slot_round_exact eb cb i within count pb xb nb activeB
  refine ⟨ta, tb, _, runA.toReplay, ?_, curA, curB, ptrA, ptrB, countA, countB, ?_, ?_⟩
  · simpa only [same.code, same.slotBase] using runB.toReplay
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact keptA r pc next x5 h20 h21
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact keptB r pc next x5 h20 h21


theorem public_families {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i : Nat) (within : i < slots) :
    mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view q b) (slotBase q b i + 80#64) 8 ∧
    mappedBytes (view p a) (candidateBase a + 8#64) 8 = mappedBytes (view q b) (candidateBase b + 8#64) 8 := by
  have slotEq := congrArg Discv5.IPFits.Endpoint.family (congrArg Slot.endpoint (same.slot i within))
  have candidateEq := congrArg Discv5.IPFits.Endpoint.family same.candidate
  constructor
  · simpa [slot, endpoint, Discv5.IPLAN.RISCV64.family, BitVec.add_assoc] using slotEq
  · simpa [candidate, endpoint, Discv5.IPLAN.RISCV64.family] using candidateEq

theorem public_family_mismatch_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (count excluded : Address)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count)
    (active : (view p a).byteAt (slotBase p a i + 104#64) ≠ 0#8)
    (different : slotBase p a i ≠ excluded)
    (familyDifferent : mappedBytes (view p a) (slotBase p a i + 80#64) 8 ≠ mappedBytes (view p a) (candidateBase a + 8#64) 8) :
    ∃ ta tb trace, Replay baseA (returnPC a) sa trace ta ∧ Replay baseB (returnPC b) sb trace tb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) ta ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) tb ∧
      ta.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ tb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      ta.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ tb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → ta.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → tb.regs.get? r = sb.regs.get? r) := by
  have activeB : (view q b).byteAt (slotBase q b i + 104#64) ≠ 0#8 := by
    intro zero
    exact active ((public_slot_active_zero same i within).mpr zero)
  have differentB : slotBase q b i ≠ excluded := by simpa only [same.slotBase] using different
  have families := public_families same i within
  have familyDifferentB : mappedBytes (view q b) (slotBase q b i + 80#64) 8 ≠ mappedBytes (view q b) (candidateBase b + 8#64) 8 := by
    rw [← families.1, ← families.2]
    exact familyDifferent
  obtain ⟨ta, runA, curA, ptrA, countA, keptA⟩ := active_family_mismatch_round_exact ea ca i within count excluded pa xa ka na active different familyDifferent
  obtain ⟨tb, runB, curB, ptrB, countB, keptB⟩ := active_family_mismatch_round_exact eb cb i within count excluded pb xb kb nb activeB differentB familyDifferentB
  refine ⟨ta, tb, _, runA.toReplay, ?_, curA, curB, ptrA, ptrB, countA, countB, ?_, ?_⟩
  · simpa only [same.code, same.slotBase, same.candidatePointer] using runB.toReplay
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    have x6 : r ≠ .x6 := by intro eq; subst r; cases writable
    exact keptA r pc next x5 x6 h20 h21
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    have x6 : r ≠ .x6 := by intro eq; subst r; cases writable
    exact keptB r pc next x5 x6 h20 h21


theorem public_prefix_call {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (ca : Cursor p a baseA 63 sa) (cb : Cursor q b baseB 63 sb)
    (la : sa.regs.get? .x10 = some (slotBase p a i + 88#64)) (lb : sb.regs.get? .x10 = some (slotBase q b i + 88#64))
    (ra : sa.regs.get? .x11 = some (candidateBase a + 16#64)) (rb : sb.regs.get? .x11 = some (candidateBase b + 16#64))
    (na : sa.regs.get? .x12 = some plen) (nb : sb.regs.get? .x12 = some plen) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 64 fa ∧ Cursor q b baseB 64 fb ∧
      fa.regs.get? .x10 = some (Discv5.Requirements.PrefixEqual.RISCV64.referenceResult (view p (enterPrefix sa baseA)) (enterPrefix sa baseA)) ∧
      fb.regs.get? .x10 = some (Discv5.Requirements.PrefixEqual.RISCV64.referenceResult (view q (enterPrefix sb baseB)) (enterPrefix sb baseB)) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨fa, ta, runA, keptA, returnedA, resultA⟩ := prefix_child_completed ea ca i within plen bits la ra na
  obtain ⟨fb, tb, runB, keptB, returnedB, resultB⟩ := prefix_child_completed eb cb i within plen bits lb rb nb
  have traceEq := prefix_child_public_trace ea eb same i within plen bits ca cb la lb ra rb na nb runA runB
  have callA := invoke_prefix ea ca
  have callB := invoke_prefix eb cb
  have insideA : prefixTarget baseA ≠ returnPC a := by
    intro eq
    have own := address_span ea.prefixValid (off := 0) (width := 1) (by change 0 + 1 ≤ 60; decide) 0 (by decide)
    have code : InputCode baseA (prefixTarget baseA) := .inr (.inr (by simpa [prefixCode] using own))
    exact ea.linkApart.1 (eq ▸ code)
  have insideB : prefixTarget baseB ≠ returnPC b := by
    intro eq
    have own := address_span eb.prefixValid (off := 0) (width := 1) (by change 0 + 1 ≤ 60; decide) 0 (by decide)
    have code : InputCode baseB (prefixTarget baseB) := .inr (.inr (by simpa [prefixCode] using own))
    exact eb.linkApart.1 (eq ▸ code)
  have replayA : Replay baseA (returnPC a) (enterPrefix sa baseA) (ta.map Event.prefix) fa := by
    simpa using (Replay.prefixCall callA.2.2.1 insideA runA ⟨siteAt 64, site_mem 64, returnedA⟩ (Replay.done fa))
  have replayB : Replay baseB (returnPC b) (enterPrefix sb baseB) (tb.map Event.prefix) fb := by
    simpa using (Replay.prefixCall callB.2.2.1 insideB runB ⟨siteAt 64, site_mem 64, returnedB⟩ (Replay.done fb))
  have cursorA : Cursor p a baseA 64 fa := ⟨returnedA, callA.2.1.prefixFrame keptA,
    (keptA.registers .x2 rfl).trans callA.2.2.2.2.1, by
      intro j hj k hk
      rw [keptA.memory]
      exact callA.2.2.2.2.2 j hj k hk⟩
  have cursorB : Cursor q b baseB 64 fb := ⟨returnedB, callB.2.1.prefixFrame keptB,
    (keptB.registers .x2 rfl).trans callB.2.2.2.2.1, by
      intro j hj k hk
      rw [keptB.memory]
      exact callB.2.2.2.2.2 j hj k hk⟩
  refine ⟨fa, fb, _, callA.1.toReplay.append replayA, ?_, cursorA, cursorB, resultA, resultB, ?_, ?_⟩
  · simpa only [same.code, traceEq] using callB.1.toReplay.append replayB
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; contradiction
    have notNext : r ≠ .nextPC := by intro eq; subst r; contradiction
    rw [keptA.registers r untouched]
    unfold enterPrefix advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; contradiction
    have notNext : r ≠ .nextPC := by intro eq; subst r; contradiction
    rw [keptB.registers r untouched]
    unfold enterPrefix advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]


theorem public_slot_lan_call {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots)
    (ca : Cursor p a baseA 71 sa) (cb : Cursor q b baseB 71 sb)
    (pa : sa.regs.get? .x10 = some (slotBase p a i + 72#64)) (pb : sb.regs.get? .x10 = some (slotBase q b i + 72#64))
    (familyA : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8)
    (familyB : mappedBytes (view q b) (slotBase q b i + 80#64) 8 = mappedBytes (view q b) (candidateBase b + 8#64) 8) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 72 fa ∧ Cursor q b baseB 72 fb ∧
      fa.regs.get? .x10 = some (Discv5.IPLAN.reference (Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN sa baseA)) (slotBase p a i + 72#64)) (Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN sa baseA)) (slotBase p a i + 72#64))) ∧
      fb.regs.get? .x10 = some (Discv5.IPLAN.reference (Discv5.IPLAN.RISCV64.family (view q (enterSlotLAN sb baseB)) (slotBase q b i + 72#64)) (Discv5.IPLAN.RISCV64.address (view q (enterSlotLAN sb baseB)) (slotBase q b i + 72#64))) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨fa, ta, runA, keptA, memA, returnedA, resultA⟩ := slot_lan_completed ea ca i within pa familyA
  obtain ⟨fb, tb, runB, keptB, memB, returnedB, resultB⟩ := slot_lan_completed eb cb i within pb familyB
  have traceEq := slot_lan_public_trace ea eb same i within ca cb pa pb familyA familyB runA runB
  have callA := invoke_slot_lan ea ca
  have callB := invoke_slot_lan eb cb
  have replayA : Replay baseA (returnPC a) (enterSlotLAN sa baseA) (ta.map Event.lan) fa := by
    simpa using (Replay.lan callA.2.2.1 (lan_target_inside ea) runA ⟨siteAt 72, site_mem 72, returnedA⟩ (Replay.done fa))
  have replayB : Replay baseB (returnPC b) (enterSlotLAN sb baseB) (tb.map Event.lan) fb := by
    simpa using (Replay.lan callB.2.2.1 (lan_target_inside eb) runB ⟨siteAt 72, site_mem 72, returnedB⟩ (Replay.done fb))
  have cursorA : Cursor p a baseA 72 fa := ⟨returnedA, callA.2.1.lanFrame keptA memA,
    (keptA.registers .x2 rfl).trans callA.2.2.2.2.1, by
      intro j hj k hk
      rw [memA]
      exact callA.2.2.2.2.2 j hj k hk⟩
  have cursorB : Cursor q b baseB 72 fb := ⟨returnedB, callB.2.1.lanFrame keptB memB,
    (keptB.registers .x2 rfl).trans callB.2.2.2.2.1, by
      intro j hj k hk
      rw [memB]
      exact callB.2.2.2.2.2 j hj k hk⟩
  refine ⟨fa, fb, _, callA.1.toReplay.append replayA, ?_, cursorA, cursorB, resultA, resultB, ?_, ?_⟩
  · simpa only [same.code, traceEq] using callB.1.toReplay.append replayB
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [keptA.registers r untouched]
    unfold enterSlotLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [keptB.registers r untouched]
    unfold enterSlotLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]


theorem public_family_match_to_prefix {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (excluded : Address)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (active : (view p a).byteAt (slotBase p a i + 104#64) ≠ 0#8)
    (different : slotBase p a i ≠ excluded)
    (familySame : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8) :
    ∃ ta tb trace, Replay baseA (returnPC a) sa trace ta ∧ Replay baseB (returnPC b) sb trace tb ∧
      Cursor p a baseA 60 ta ∧ Cursor q b baseB 60 tb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → ta.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → tb.regs.get? r = sb.regs.get? r) := by
  have activeB : (view q b).byteAt (slotBase q b i + 104#64) ≠ 0#8 := by
    intro zero
    exact active ((public_slot_active_zero same i within).mpr zero)
  have differentB : slotBase q b i ≠ excluded := by simpa only [same.slotBase] using different
  have families := public_families same i within
  have familySameB : mappedBytes (view q b) (slotBase q b i + 80#64) 8 = mappedBytes (view q b) (candidateBase b + 8#64) 8 := by
    rw [← families.1, ← families.2]
    exact familySame
  obtain ⟨ta, runA, curA, keptA⟩ := active_family_match_to_prefix_exact ea ca i within excluded pa xa ka active different familySame
  obtain ⟨tb, runB, curB, keptB⟩ := active_family_match_to_prefix_exact eb cb i within excluded pb xb kb activeB differentB familySameB
  refine ⟨ta, tb, _, runA.toReplay, ?_, curA, curB, keptA, keptB⟩
  simpa only [same.code, same.slotBase, same.candidatePointer] using runB.toReplay


theorem public_prefix_arguments {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (plen : Address) (ca : Cursor p a baseA 60 sa) (cb : Cursor q b baseB 60 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (na : sa.regs.get? .x24 = some plen) (nb : sb.regs.get? .x24 = some plen) :
    ∃ ta tb trace, Replay baseA (returnPC a) sa trace ta ∧ Replay baseB (returnPC b) sb trace tb ∧
      Cursor p a baseA 63 ta ∧ Cursor q b baseB 63 tb ∧
      ta.regs.get? .x10 = some (slotBase p a i + 88#64) ∧ tb.regs.get? .x10 = some (slotBase q b i + 88#64) ∧
      ta.regs.get? .x11 = some (candidateBase a + 16#64) ∧ tb.regs.get? .x11 = some (candidateBase b + 16#64) ∧
      ta.regs.get? .x12 = some plen ∧ tb.regs.get? .x12 = some plen ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → ta.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → tb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ta, runA, curA, la, ra, na', keptA⟩ := prefix_arguments_exact ea ca (slotBase p a i) (candidateBase a) plen pa ka na
  obtain ⟨tb, runB, curB, lb, rb, nb', keptB⟩ := prefix_arguments_exact eb cb (slotBase q b i) (candidateBase b) plen pb kb nb
  refine ⟨ta, tb, _, runA.toReplay, ?_, curA, curB, la, lb, ra, rb, na', nb', keptA, keptB⟩
  simpa only [same.code] using runB.toReplay


theorem public_prefix_from_slot {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (ca : Cursor p a baseA 60 sa) (cb : Cursor q b baseB 60 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (na : sa.regs.get? .x24 = some plen) (nb : sb.regs.get? .x24 = some plen) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 64 fa ∧ Cursor q b baseB 64 fb ∧
      fa.regs.get? .x10 = some (Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat) ∧
      fb.regs.get? .x10 = some (Discv5.Reference.prefixEqual (slot q b i).endpoint.byte (candidate q b).byte plen.toNat) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ta, tb, trace, runA, runB, curA, curB, la, lb, ra, rb, na', nb', keptA, keptB⟩ :=
    public_prefix_arguments ea eb same i plen ca cb pa pb ka kb na nb
  have resultA := prefix_child_result ea curA i within plen bits la ra na'
  have resultB := prefix_child_result eb curB i within plen bits lb rb nb'
  obtain ⟨fa, fb, tail, callA, callB, endA, endB, valA, valB, preserveA, preserveB⟩ :=
    public_prefix_call ea eb same i within plen bits curA curB la lb ra rb na' nb'
  refine ⟨fa, fb, trace ++ tail, runA.append callA, runB.append callB, endA, endB, ?_, ?_, ?_, ?_⟩
  · simpa only [resultA] using valA
  · simpa only [resultB] using valB
  · intro r writable link
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x10 : r ≠ .x10 := by intro eq; subst r; cases writable
    have x11 : r ≠ .x11 := by intro eq; subst r; cases writable
    have x12 : r ≠ .x12 := by intro eq; subst r; cases writable
    exact (preserveA r writable link).trans (keptA r pc next x10 x11 x12)
  · intro r writable link
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x10 : r ≠ .x10 := by intro eq; subst r; cases writable
    have x11 : r ≠ .x11 := by intro eq; subst r; cases writable
    have x12 : r ≠ .x12 := by intro eq; subst r; cases writable
    exact (preserveB r writable link).trans (keptB r pc next x10 x11 x12)


theorem public_prefix_mismatch_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen count : Address) (bits : plen.toNat ≤ 128)
    (ca : Cursor p a baseA 60 sa) (cb : Cursor q b baseB 60 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (na : sa.regs.get? .x24 = some plen) (nb : sb.regs.get? .x24 = some plen)
    (za : sa.regs.get? .x21 = some count) (zb : sb.regs.get? .x21 = some count)
    (different : Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat = 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, trace, runA, runB, curA, curB, valA, valB, keptA, keptB⟩ :=
    public_prefix_from_slot ea eb same i within plen bits ca cb pa pb ka kb na nb
  have differentB : Discv5.Reference.prefixEqual (slot q b i).endpoint.byte (candidate q b).byte plen.toNat = 0#64 := by
    simpa only [same.slot i within, same.candidate] using different
  rw [different] at valA
  rw [differentB] at valB
  have gateA := prefix_result_gate ea curA 0#64 valA
  have gateB := prefix_result_gate eb curB 0#64 valB
  let va := advance ua (sitePC baseA 77)
  let vb := advance ub (sitePC baseB 77)
  have ptrA : va.regs.get? .x20 = some (slotBase p a i) := by
    unfold va advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (keptA .x20 rfl (by decide)).trans pa
  have ptrB : vb.regs.get? .x20 = some (slotBase q b i) := by
    unfold vb advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (keptB .x20 rfl (by decide)).trans pb
  have countA : va.regs.get? .x21 = some count := by
    unfold va advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (keptA .x21 rfl (by decide)).trans za
  have countB : vb.regs.get? .x21 = some count := by
    unfold vb advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (keptB .x21 rfl (by decide)).trans zb
  obtain ⟨fa, tailA, endA, endPtrA, endCountA, preserveA⟩ := finish_scan_iteration_exact ea gateA.2 _ _ ptrA countA
  obtain ⟨fb, tailB, endB, endPtrB, endCountB, preserveB⟩ := finish_scan_iteration_exact eb gateB.2 _ _ ptrB countB
  refine ⟨fa, fb, trace ++ [Event.caller (callerEvent baseA 64)] ++ ([callerEvent baseA 77, callerEvent baseA 78, callerEvent baseA 79].map Event.caller), ?_, ?_, endA, endB, endPtrA, endPtrB, endCountA, endCountB, ?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil, List.append_assoc] using runA.append (gateA.1.toReplay.append tailA.toReplay)
  · simpa only [same.code, List.map_cons, List.map_nil, List.append_assoc] using runB.append (gateB.1.toReplay.append tailB.toReplay)
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    rw [preserveA r pc next h20 h21]
    unfold advance
    repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ next]
    exact keptA r writable link
  · intro r writable link h20 h21
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    rw [preserveB r pc next h20 h21]
    unfold advance
    repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ next]
    exact keptB r writable link


theorem count_matching_slot_public_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 73 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 73, callerEvent base 74 (slotBase p initial i + 105#64), callerEvent base 75] ++ if scope = bucket then [callerEvent base 76] else []) t ∧ Cursor p initial base 77 t ∧
      t.regs.get? .x20 = some (slotBase p initial i) ∧ t.regs.get? .x21 = some count ∧
      t.regs.get? .x22 = some (total + 1#64) ∧
      t.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
  let u := advanceData s (sitePC base 74) .x22 (total + 1#64)
  have first := increment_total entry cursor total totalReg
  have hp : u.regs.get? .x20 = some (slotBase p initial i) :=
    written_read _ _ (by decide) (by decide) (by decide) pointer
  let v := advanceData u (sitePC base 75) .x5 scope
  have second := read_slot_scope entry first.2 i within hp
  have hs : v.regs.get? .x5 = some scope := written_value _ _ (by decide)
  have hb : v.regs.get? .x18 = some bucket := by
    unfold v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact wanted
  have gate := scope_gate entry second.2 scope bucket hs hb
  by_cases same : scope = bucket
  · dsimp only at gate
    rw [if_pos same] at gate
    let w := advance v (sitePC base 76)
    have countBefore : w.regs.get? .x23 = some bucketCount := by
      unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact bucketReg
    let z := advanceData w (sitePC base 77) .x23 (bucketCount + 1#64)
    have inc := increment_bucket entry gate.2 bucketCount countBefore
    refine ⟨z, ?_, inc.2, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [scope] at same
      simpa [z, w, v, u, scope, same, List.append_assoc] using first.1.append (second.1.append (gate.1.append inc.1))
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact pointer
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact countReg
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    · change z.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64)
      rw [if_pos same]
      exact written_value _ _ (by decide)
    · intro r hpc hn h5 h22 h23
      unfold z w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22] | rw [read_put_other _ _ _ _ h23]
  · dsimp only at gate
    rw [if_neg same] at gate
    let w := advance v (sitePC base 77)
    refine ⟨w, ?_, gate.2, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [scope] at same
      simpa [same] using first.1.append (second.1.append gate.1)
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact pointer
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact countReg
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    · change w.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64)
      rw [if_neg same, BitVec.add_zero]
      unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact bucketReg
    · intro r hpc hn h5 h22 h23
      unfold w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22]



theorem public_count_matching_slot {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (ca : Cursor p a baseA 73 sa) (cb : Cursor q b baseB 73 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 77 fa ∧ Cursor q b baseB 77 fb ∧
      fa.regs.get? .x20 = some (slotBase p a i) ∧ fb.regs.get? .x20 = some (slotBase q b i) ∧
      fa.regs.get? .x21 = some count ∧ fb.regs.get? .x21 = some count ∧
      fa.regs.get? .x22 = some (total + 1#64) ∧ fb.regs.get? .x22 = some (total + 1#64) ∧
      fa.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      fb.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  have scope : (view p a).byteAt (slotBase p a i + 105#64) = (view q b).byteAt (slotBase q b i + 105#64) := by
    have h := congrArg Slot.bucket (same.slot i within)
    exact h
  obtain ⟨fa, runA, curA, ptrA, countA, totalA, bucketA, keptA⟩ := count_matching_slot_public_exact ea ca i within total bucketCount bucket count pa ta ba wa na
  obtain ⟨fb, runB, curB, ptrB, countB, totalB, bucketB, keptB⟩ := count_matching_slot_public_exact eb cb i within total bucketCount bucket count pb tb bb wb nb
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, curB, ptrA, ptrB, countA, countB, totalA, totalB, bucketA, ?_, keptA, keptB⟩
  · rw [scope]
    simpa only [same.code, same.slotBase] using runB.toReplay
  · simpa only [scope] using bucketB


theorem public_lan_policy_zero {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) :
    mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 ↔
    mappedBytes (view q b) ((stateBase q b + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 := by
  have policyEq := congrArg Policy.limitLAN same.policy
  change (mappedBytes (view p a) (stateBase p a + 0x828#64) 8 != 0#64) =
    (mappedBytes (view q b) (stateBase q b + 0x828#64) 8 != 0#64) at policyEq
  by_cases left : mappedBytes (view p a) (stateBase p a + 0x828#64) 8 = 0#64 <;>
    by_cases right : mappedBytes (view q b) (stateBase q b + 0x828#64) 8 = 0#64 <;>
    simp_all

theorem public_enabled_lan_bypass {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 65 sa) (cb : Cursor q b baseB 65 sb)
    (saState : sa.regs.get? .x25 = some (stateBase p a)) (sbState : sb.regs.get? .x25 = some (stateBase q b))
    (enabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 73 fa ∧ Cursor q b baseB 73 fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fb.regs.get? r = sb.regs.get? r) := by
  have enabledB : mappedBytes (view q b) ((stateBase q b + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64 := by
    intro zero
    exact enabled ((public_lan_policy_zero same).mpr zero)
  obtain ⟨fa, runA, curA, keptA⟩ := enabled_scan_lan_bypass_exact ea ca saState enabled
  obtain ⟨fb, runB, curB, keptB⟩ := enabled_scan_lan_bypass_exact eb cb sbState enabledB
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, curB, keptA, keptB⟩
  simpa only [same.code, same.state] using runB.toReplay


theorem public_enabled_counted_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (ca : Cursor p a baseA 65 sa) (cb : Cursor q b baseB 65 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (enabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (total + 1#64) ∧ fb.regs.get? .x22 = some (total + 1#64) ∧
      fa.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧ fb.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ := public_enabled_lan_bypass ea eb same ca cb stateA stateB enabled
  have ptrA := (keptA .x20 (by decide) (by decide) (by decide) (by decide)).trans pa
  have ptrB := (keptB .x20 (by decide) (by decide) (by decide) (by decide)).trans pb
  have totA := (keptA .x22 (by decide) (by decide) (by decide) (by decide)).trans ta
  have totB := (keptB .x22 (by decide) (by decide) (by decide) (by decide)).trans tb
  have buckA := (keptA .x23 (by decide) (by decide) (by decide) (by decide)).trans ba
  have buckB := (keptB .x23 (by decide) (by decide) (by decide) (by decide)).trans bb
  have wantA := (keptA .x18 (by decide) (by decide) (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide) (by decide) (by decide)).trans wb
  have numA := (keptA .x21 (by decide) (by decide) (by decide) (by decide)).trans na
  have numB := (keptB .x21 (by decide) (by decide) (by decide) (by decide)).trans nb
  obtain ⟨va, vb, middle, countA, countB, atA, atB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
    public_count_matching_slot ea eb same i within total bucketCount bucket count curA curB ptrA ptrB totA totB buckA buckB wantA wantB numA numB
  obtain ⟨fa, tailA, endA, endPtrA, endNumA, keepA⟩ := finish_scan_iteration_exact ea atA _ _ ptrA' numA'
  obtain ⟨fb, tailB, endB, endPtrB, endNumB, keepB⟩ := finish_scan_iteration_exact eb atB _ _ ptrB' numB'
  refine ⟨fa, fb, pre ++ middle ++ ([callerEvent baseA 77, callerEvent baseA 78, callerEvent baseA 79].map Event.caller), ?_, ?_, endA, endB, endPtrA, endPtrB, endNumA, endNumB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (runA.append countA).append tailA.toReplay
  · simpa only [same.code] using (runB.append countB).append tailB.toReplay
  · exact (keepA .x22 (by decide) (by decide) (by decide) (by decide)).trans totA'
  · exact (keepB .x22 (by decide) (by decide) (by decide) (by decide)).trans totB'
  · exact (keepA .x23 (by decide) (by decide) (by decide) (by decide)).trans buckA'
  · exact (keepB .x23 (by decide) (by decide) (by decide) (by decide)).trans buckB'
  · intro r writable link h17 h20 h21 h22 h23
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact (keepA r pc next h20 h21).trans ((preserveA r pc next x5 h22 h23).trans (keptA r pc next h17 x5))
  · intro r writable link h17 h20 h21 h22 h23
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact (keepB r pc next h20 h21).trans ((preserveB r pc next x5 h22 h23).trans (keptB r pc next h17 x5))


theorem public_prefix_nonzero_gate {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 64 sa) (cb : Cursor q b baseB 64 sb) (value : Address) (nonzero : value ≠ 0#64)
    (va : sa.regs.get? .x10 = some value) (vb : sb.regs.get? .x10 = some value) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 65 fa ∧ Cursor q b baseB 65 fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → fb.regs.get? r = sb.regs.get? r) := by
  have stepA := prefix_result_gate ea ca value va
  have stepB := prefix_result_gate eb cb value vb
  rw [if_neg nonzero] at stepA stepB
  refine ⟨advance sa (sitePC baseA 65), advance sb (sitePC baseB 65), _, stepA.1.toReplay, ?_, stepA.2, stepB.2, ?_, ?_⟩
  · simpa only [same.code] using stepB.1.toReplay
  · intro r pc next
    unfold advance
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]
  · intro r pc next
    unfold advance
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]


theorem public_disabled_lan_to_call {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (ca : Cursor p a baseA 65 sa) (cb : Cursor q b baseB 65 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (disabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 71 fa ∧ Cursor q b baseB 71 fb ∧
      fa.regs.get? .x10 = some (slotBase p a i + 72#64) ∧ fb.regs.get? .x10 = some (slotBase q b i + 72#64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → r ≠ .x10 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → r ≠ .x10 → fb.regs.get? r = sb.regs.get? r) := by
  have disabledB := (public_lan_policy_zero same).mp disabled
  obtain ⟨fa, runA, curA, argA, keptA⟩ := disabled_scan_lan_to_call_exact ea ca i stateA pa disabled
  obtain ⟨fb, runB, curB, argB, keptB⟩ := disabled_scan_lan_to_call_exact eb cb i stateB pb disabledB
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, curB, argA, argB, keptA, keptB⟩
  simpa only [same.code, same.state] using runB.toReplay


theorem public_slot_lan_from_scan {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (ca : Cursor p a baseA 65 sa) (cb : Cursor q b baseB 65 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (disabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (familyA : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 72 fa ∧ Cursor q b baseB 72 fb ∧
      fa.regs.get? .x10 = some (Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address) ∧
      fb.regs.get? .x10 = some (Discv5.IPLAN.reference (slot q b i).endpoint.family (slot q b i).endpoint.address) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → fb.regs.get? r = sb.regs.get? r) := by
  have families := public_families same i within
  have familyB : mappedBytes (view q b) (slotBase q b i + 80#64) 8 = mappedBytes (view q b) (candidateBase b + 8#64) 8 := by
    rw [← families.1, ← families.2]
    exact familyA
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, argA, argB, keptA, keptB⟩ :=
    public_disabled_lan_to_call ea eb same i ca cb stateA stateB pa pb disabled
  obtain ⟨fa, fb, tail, callA, callB, endA, endB, valA, valB, preserveA, preserveB⟩ :=
    public_slot_lan_call ea eb same i within curA curB argA argB familyA familyB
  rw [slot_lan_reference ea curA i within] at valA
  rw [slot_lan_reference eb curB i within] at valB
  refine ⟨fa, fb, pre ++ tail, runA.append callA, runB.append callB, endA, endB, valA, valB, ?_, ?_⟩
  · intro r writable link h17
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    have x10 : r ≠ .x10 := by intro eq; subst r; cases writable
    exact (preserveA r writable link).trans (keptA r pc next h17 x5 x10)
  · intro r writable link h17
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    have x10 : r ≠ .x10 := by intro eq; subst r; cases writable
    exact (preserveB r writable link).trans (keptB r pc next h17 x5 x10)


theorem public_slot_lan_result_gate {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 72 sa) (cb : Cursor q b baseB 72 sb) (value : Address)
    (va : sa.regs.get? .x10 = some value) (vb : sb.regs.get? .x10 = some value) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if value = 0#64 then 73 else 77) fa ∧ Cursor q b baseB (if value = 0#64 then 73 else 77) fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → fb.regs.get? r = sb.regs.get? r) := by
  have stepA := scan_lan_result_gate ea ca value va
  have stepB := scan_lan_result_gate eb cb value vb
  refine ⟨advance sa (sitePC baseA (if value = 0#64 then 73 else 77)), advance sb (sitePC baseB (if value = 0#64 then 73 else 77)), _, stepA.1.toReplay, ?_, stepA.2, stepB.2, ?_, ?_⟩
  · simpa only [same.code] using stepB.1.toReplay
  · intro r pc next
    unfold advance
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]
  · intro r pc next
    unfold advance
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]


theorem public_counted_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (ca : Cursor p a baseA 73 sa) (cb : Cursor q b baseB 73 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (total + 1#64) ∧ fb.regs.get? .x22 = some (total + 1#64) ∧
      fa.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧ fb.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, middle, runA, runB, curA, curB, ptrA, ptrB, numA, numB, totA, totB, buckA, buckB, keptA, keptB⟩ :=
    public_count_matching_slot ea eb same i within total bucketCount bucket count ca cb pa pb ta tb ba bb wa wb na nb
  obtain ⟨fa, tailA, endA, endPtrA, endNumA, keepA⟩ := finish_scan_iteration_exact ea curA _ _ ptrA numA
  obtain ⟨fb, tailB, endB, endPtrB, endNumB, keepB⟩ := finish_scan_iteration_exact eb curB _ _ ptrB numB
  refine ⟨fa, fb, middle ++ ([callerEvent baseA 77, callerEvent baseA 78, callerEvent baseA 79].map Event.caller), ?_, ?_, endA, endB, endPtrA, endPtrB, endNumA, endNumB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact runA.append tailA.toReplay
  · simpa only [same.code] using runB.append tailB.toReplay
  · exact (keepA .x22 (by decide) (by decide) (by decide) (by decide)).trans totA
  · exact (keepB .x22 (by decide) (by decide) (by decide) (by decide)).trans totB
  · exact (keepA .x23 (by decide) (by decide) (by decide) (by decide)).trans buckA
  · exact (keepB .x23 (by decide) (by decide) (by decide) (by decide)).trans buckB
  · intro r pc next h5 h20 h21 h22 h23
    exact (keepA r pc next h20 h21).trans (keptA r pc next h5 h22 h23)
  · intro r pc next h5 h20 h21 h22 h23
    exact (keepB r pc next h20 h21).trans (keptB r pc next h5 h22 h23)


theorem public_slot_lan_result_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (value total bucketCount bucket count : Address)
    (ca : Cursor p a baseA 72 sa) (cb : Cursor q b baseB 72 sb)
    (va : sa.regs.get? .x10 = some value) (vb : sb.regs.get? .x10 = some value)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (if value = 0#64 then total + 1#64 else total) ∧ fb.regs.get? .x22 = some (if value = 0#64 then total + 1#64 else total) ∧
      fa.regs.get? .x23 = some (if value = 0#64 then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      fb.regs.get? .x23 = some (if value = 0#64 then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ := public_slot_lan_result_gate ea eb same ca cb value va vb
  have ptrA := (keptA .x20 (by decide) (by decide)).trans pa
  have ptrB := (keptB .x20 (by decide) (by decide)).trans pb
  have totA := (keptA .x22 (by decide) (by decide)).trans ta
  have totB := (keptB .x22 (by decide) (by decide)).trans tb
  have buckA := (keptA .x23 (by decide) (by decide)).trans ba
  have buckB := (keptB .x23 (by decide) (by decide)).trans bb
  have wantA := (keptA .x18 (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide)).trans wb
  have numA := (keptA .x21 (by decide) (by decide)).trans na
  have numB := (keptB .x21 (by decide) (by decide)).trans nb
  by_cases zero : value = 0#64
  · simp only [if_pos zero] at curA curB ⊢
    obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
      public_counted_round ea eb same i within total bucketCount bucket count curA curB ptrA ptrB totA totB buckA buckB wantA wantB numA numB
    refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', ?_, ?_⟩
    · intro r pc next h5 h20 h21 h22 h23
      exact (preserveA r pc next h5 h20 h21 h22 h23).trans (keptA r pc next)
    · intro r pc next h5 h20 h21 h22 h23
      exact (preserveB r pc next h5 h20 h21 h22 h23).trans (keptB r pc next)
  · simp only [if_neg zero] at curA curB ⊢
    obtain ⟨fa, tailA, endA, ptrA', numA', preserveA⟩ := finish_scan_iteration_exact ea curA _ _ ptrA numA
    obtain ⟨fb, tailB, endB, ptrB', numB', preserveB⟩ := finish_scan_iteration_exact eb curB _ _ ptrB numB
    refine ⟨fa, fb, pre ++ ([callerEvent baseA 77, callerEvent baseA 78, callerEvent baseA 79].map Event.caller), ?_, ?_, endA, endB, ptrA', ptrB', numA', numB', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact runA.append tailA.toReplay
    · simpa only [same.code] using runB.append tailB.toReplay
    · exact (preserveA .x22 (by decide) (by decide) (by decide) (by decide)).trans totA
    · exact (preserveB .x22 (by decide) (by decide) (by decide) (by decide)).trans totB
    · exact (preserveA .x23 (by decide) (by decide) (by decide) (by decide)).trans buckA
    · exact (preserveB .x23 (by decide) (by decide) (by decide) (by decide)).trans buckB
    · intro r pc next h5 h20 h21 h22 h23
      exact (preserveA r pc next h20 h21).trans (keptA r pc next)
    · intro r pc next h5 h20 h21 h22 h23
      exact (preserveB r pc next h20 h21).trans (keptB r pc next)


theorem public_disabled_lan_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (ca : Cursor p a baseA 65 sa) (cb : Cursor q b baseB 65 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (disabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (family : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    let value := Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (if value = 0#64 then total + 1#64 else total) ∧ fb.regs.get? .x22 = some (if value = 0#64 then total + 1#64 else total) ∧
      fa.regs.get? .x23 = some (if value = 0#64 then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      fb.regs.get? .x23 = some (if value = 0#64 then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, valA, valB, keptA, keptB⟩ :=
    public_slot_lan_from_scan ea eb same i within ca cb stateA stateB pa pb disabled family
  let value := Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address
  have valueB : ub.regs.get? .x10 = some value := by
    simpa only [value, same.slot i within] using valB
  have ptrA := (keptA .x20 rfl (by decide) (by decide)).trans pa
  have ptrB := (keptB .x20 rfl (by decide) (by decide)).trans pb
  have totA := (keptA .x22 rfl (by decide) (by decide)).trans ta
  have totB := (keptB .x22 rfl (by decide) (by decide)).trans tb
  have buckA := (keptA .x23 rfl (by decide) (by decide)).trans ba
  have buckB := (keptB .x23 rfl (by decide) (by decide)).trans bb
  have wantA := (keptA .x18 rfl (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 rfl (by decide) (by decide)).trans wb
  have numA := (keptA .x21 rfl (by decide) (by decide)).trans na
  have numB := (keptB .x21 rfl (by decide) (by decide)).trans nb
  obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
    public_slot_lan_result_round ea eb same i within value total bucketCount bucket count curA curB valA valueB ptrA ptrB totA totB buckA buckB wantA wantB numA numB
  refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', ?_, ?_⟩
  · intro r writable link h17 h20 h21 h22 h23
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact (preserveA r pc next x5 h20 h21 h22 h23).trans (keptA r writable link h17)
  · intro r writable link h17 h20 h21 h22 h23
    have pc : r ≠ .PC := by intro eq; subst r; cases writable
    have next : r ≠ .nextPC := by intro eq; subst r; cases writable
    have x5 : r ≠ .x5 := by intro eq; subst r; cases writable
    exact (preserveB r pc next x5 h20 h21 h22 h23).trans (keptB r writable link h17)


theorem public_prefix_match_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (value total bucketCount bucket count : Address) (nonzero : value ≠ 0#64)
    (ca : Cursor p a baseA 64 sa) (cb : Cursor q b baseB 64 sb)
    (va : sa.regs.get? .x10 = some value) (vb : sb.regs.get? .x10 = some value)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (family : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    let disabled := mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
    let lan := Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address
    let hit := if disabled then lan = 0#64 else True
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (if hit then total + 1#64 else total) ∧ fb.regs.get? .x22 = some (if hit then total + 1#64 else total) ∧
      fa.regs.get? .x23 = some (if hit then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      fb.regs.get? .x23 = some (if hit then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ := public_prefix_nonzero_gate ea eb same ca cb value nonzero va vb
  have stA := (keptA .x25 (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 (by decide) (by decide)).trans stateB
  have ptrA := (keptA .x20 (by decide) (by decide)).trans pa
  have ptrB := (keptB .x20 (by decide) (by decide)).trans pb
  have totA := (keptA .x22 (by decide) (by decide)).trans ta
  have totB := (keptB .x22 (by decide) (by decide)).trans tb
  have buckA := (keptA .x23 (by decide) (by decide)).trans ba
  have buckB := (keptB .x23 (by decide) (by decide)).trans bb
  have wantA := (keptA .x18 (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide)).trans wb
  have numA := (keptA .x21 (by decide) (by decide)).trans na
  have numB := (keptB .x21 (by decide) (by decide)).trans nb
  by_cases disabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
  · obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
      public_disabled_lan_round ea eb same i within total bucketCount bucket count curA curB stA stB disabled family ptrA ptrB totA totB buckA buckB wantA wantB numA numB
    refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, endA, endB, ptrA', ptrB', numA', numB', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [if_pos disabled] using totA'
    · simpa only [if_pos disabled] using totB'
    · simpa only [if_pos disabled] using buckA'
    · simpa only [if_pos disabled] using buckB'
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      exact (preserveA r wl link h17 h20 h21 h22 h23).trans (keptA r pc next)
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      exact (preserveB r wl link h17 h20 h21 h22 h23).trans (keptB r pc next)
  · obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
      public_enabled_counted_round ea eb same i within total bucketCount bucket count curA curB stA stB disabled ptrA ptrB totA totB buckA buckB wantA wantB numA numB
    refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, endA, endB, ptrA', ptrB', numA', numB', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [if_neg disabled, if_true] using totA'
    · simpa only [if_neg disabled, if_true] using totB'
    · simpa only [if_neg disabled, if_true] using buckA'
    · simpa only [if_neg disabled, if_true] using buckB'
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      exact (preserveA r wp link h17 h20 h21 h22 h23).trans (keptA r pc next)
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      exact (preserveB r wp link h17 h20 h21 h22 h23).trans (keptB r pc next)


theorem public_prefix_match_from_slot {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen total bucketCount bucket count : Address) (bits : plen.toNat ≤ 128)
    (ca : Cursor p a baseA 60 sa) (cb : Cursor q b baseB 60 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (xa : sa.regs.get? .x24 = some plen) (xb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (family : mappedBytes (view p a) (slotBase p a i + 80#64) 8 = mappedBytes (view p a) (candidateBase a + 8#64) 8)
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count)
    (nonzero : Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat ≠ 0#64) :
    let scope := ((view p a).byteAt (slotBase p a i + 105#64)).zeroExtend 64
    let disabled := mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
    let lan := Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address
    let hit := if disabled then lan = 0#64 else True
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa ∧
      Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb ∧
      fa.regs.get? .x20 = some (slotBase p a i + 448#64) ∧ fb.regs.get? .x20 = some (slotBase q b i + 448#64) ∧
      fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧ fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      fa.regs.get? .x22 = some (if hit then total + 1#64 else total) ∧ fb.regs.get? .x22 = some (if hit then total + 1#64 else total) ∧
      fa.regs.get? .x23 = some (if hit then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      fb.regs.get? .x23 = some (if hit then bucketCount + if scope = bucket then 1#64 else 0#64 else bucketCount) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, valA, valB, keptA, keptB⟩ :=
    public_prefix_from_slot ea eb same i within plen bits ca cb pa pb ka kb xa xb
  let value := Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat
  have valueB : ub.regs.get? .x10 = some value := by simpa only [value, same.slot i within, same.candidate] using valB
  have stA := (keptA .x25 rfl (by decide)).trans stateA
  have stB := (keptB .x25 rfl (by decide)).trans stateB
  have ptrA := (keptA .x20 rfl (by decide)).trans pa
  have ptrB := (keptB .x20 rfl (by decide)).trans pb
  have totA := (keptA .x22 rfl (by decide)).trans ta
  have totB := (keptB .x22 rfl (by decide)).trans tb
  have buckA := (keptA .x23 rfl (by decide)).trans ba
  have buckB := (keptB .x23 rfl (by decide)).trans bb
  have wantA := (keptA .x18 rfl (by decide)).trans wa
  have wantB := (keptB .x18 rfl (by decide)).trans wb
  have numA := (keptA .x21 rfl (by decide)).trans na
  have numB := (keptB .x21 rfl (by decide)).trans nb
  obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
    public_prefix_match_round ea eb same i within value total bucketCount bucket count nonzero curA curB valA valueB stA stB family ptrA ptrB totA totB buckA buckB wantA wantB numA numB
  refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', ?_, ?_⟩
  · intro r wp wl link h17 h20 h21 h22 h23
    exact (preserveA r wp wl link h17 h20 h21 h22 h23).trans (keptA r wp link)
  · intro r wp wl link h17 h20 h21 h22 h23
    exact (preserveB r wp wl link h17 h20 h21 h22 h23).trans (keptB r wp link)


theorem public_match_semantics {p : Placement} {a : Machine} (i : Nat) (excluded plen : Address)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (active : (view p a).byteAt (slotBase p a i + 104#64) ≠ 0#8)
    (different : slotBase p a i ≠ excluded)
    (family : (slot p a i).endpoint.family = (candidate p a).family)
    (prefixNZ : Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat ≠ 0#64) :
    slotMatches (policy p a) (candidate p a) excluded (slot p a i) =
      decide (if mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 then
        Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address = 0#64 else True) := by
  by_cases disabled : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
  · by_cases lanZero : Discv5.IPLAN.reference (slot p a i).endpoint.family (slot p a i).endpoint.address = 0#64
    · have nonlan : (slot p a i).endpoint.isLAN = false := by
        unfold Endpoint.isLAN
        rw [lanZero]
        rfl
      have hit := slot_hit_match i excluded plen hprefix active different family prefixNZ (.inr nonlan)
      simp only [if_pos disabled, lanZero, decide_true]
      exact hit
    · have flag : (policy p a).limitLAN = false := by
        rw [slot_lan_flag, disabled]
        rfl
      have miss := slot_hit_LAN i excluded plen hprefix flag lanZero
      simp only [if_pos disabled, lanZero, decide_false]
      exact miss
  · have flag : (policy p a).limitLAN = true := by
      rw [slot_lan_flag]
      simpa using disabled
    have hit := slot_hit_match i excluded plen hprefix active different family prefixNZ (.inl flag)
    simp only [if_neg disabled, decide_true]
    exact hit


theorem public_active_match_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen excluded bucket count total bucketCount : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (pra : sa.regs.get? .x24 = some plen) (prb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count)
    (active : (view p a).byteAt (slotBase p a i + 104#64) ≠ 0#8)
    (different : slotBase p a i ≠ excluded)
    (family : (slot p a i).endpoint.family = (candidate p a).family)
    (prefixNZ : Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat ≠ 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      RoundResult p a sa baseA i excluded bucket count total bucketCount fa ∧
      RoundResult q b sb baseB i excluded bucket count total bucketCount fb := by
  have familySame := (slot_hit_family_bridge i).mp family
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ :=
    public_family_match_to_prefix ea eb same i within excluded ca cb pa pb xa xb ka kb active different familySame
  have ptrA := (keptA .x20 (by decide) (by decide) (by decide) (by decide)).trans pa
  have ptrB := (keptB .x20 (by decide) (by decide) (by decide) (by decide)).trans pb
  have candA := (keptA .x9 (by decide) (by decide) (by decide) (by decide)).trans ka
  have candB := (keptB .x9 (by decide) (by decide) (by decide) (by decide)).trans kb
  have prefixA := (keptA .x24 (by decide) (by decide) (by decide) (by decide)).trans pra
  have prefixB := (keptB .x24 (by decide) (by decide) (by decide) (by decide)).trans prb
  have stA := (keptA .x25 (by decide) (by decide) (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 (by decide) (by decide) (by decide) (by decide)).trans stateB
  have totA := (keptA .x22 (by decide) (by decide) (by decide) (by decide)).trans ta
  have totB := (keptB .x22 (by decide) (by decide) (by decide) (by decide)).trans tb
  have buckA := (keptA .x23 (by decide) (by decide) (by decide) (by decide)).trans ba
  have buckB := (keptB .x23 (by decide) (by decide) (by decide) (by decide)).trans bb
  have wantA := (keptA .x18 (by decide) (by decide) (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide) (by decide) (by decide)).trans wb
  have numA := (keptA .x21 (by decide) (by decide) (by decide) (by decide)).trans na
  have numB := (keptB .x21 (by decide) (by decide) (by decide) (by decide)).trans nb
  obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', totA', totB', buckA', buckB', preserveA, preserveB⟩ :=
    public_prefix_match_from_slot ea eb same i within plen total bucketCount bucket count bits curA curB ptrA ptrB candA candB prefixA prefixB stA stB familySame totA totB buckA buckB wantA wantB numA numB prefixNZ
  have semantics := public_match_semantics i excluded plen hprefix active different family prefixNZ
  have semanticsB : slotMatches (policy q b) (candidate q b) excluded (slot q b i) = slotMatches (policy p a) (candidate p a) excluded (slot p a i) := by
    rw [same.policy, same.candidate, same.slot i within]
  have scope : (view p a).byteAt (slotBase p a i + 105#64) = (view q b).byteAt (slotBase q b i + 105#64) := congrArg Slot.bucket (same.slot i within)
  have bucketEq : (slot q b i).bucket = (view p a).byteAt (slotBase p a i + 105#64) := scope.symm
  refine ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, ?_, ?_⟩
  · refine ⟨endA, ptrA', numA', ?_, ?_, ?_⟩
    · simpa only [semantics, decide_eq_true_eq] using totA'
    · simpa only [semantics, decide_eq_true_eq] using buckA'
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      have x5 : r ≠ .x5 := by intro eq; subst r; cases wp
      have x6 : r ≠ .x6 := by intro eq; subst r; cases wp
      exact (preserveA r wp wl link h17 h20 h21 h22 h23).trans (keptA r pc next x5 x6)
  · refine ⟨endB, ptrB', numB', ?_, ?_, ?_⟩
    · simpa only [semanticsB, semantics, decide_eq_true_eq] using totB'
    · simpa only [semanticsB, semantics, decide_eq_true_eq, bucketEq] using buckB'
    · intro r wp wl link h17 h20 h21 h22 h23
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      have x5 : r ≠ .x5 := by intro eq; subst r; cases wp
      have x6 : r ≠ .x6 := by intro eq; subst r; cases wp
      exact (preserveB r wp wl link h17 h20 h21 h22 h23).trans (keptB r pc next x5 x6)


theorem public_skip_result {p q : Placement} {a b sa sb fa fb : Machine} {baseA baseB : Address}
    (same : PublicEq p q a b baseA baseB) (i : Nat) (within : i < slots)
    (excluded bucket count total bucketCount : Address)
    (miss : slotMatches (policy p a) (candidate p a) excluded (slot p a i) = false)
    (ca : Cursor p a baseA (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fa)
    (cb : Cursor q b baseB (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) fb)
    (pa : fa.regs.get? .x20 = some (slotBase p a i + 448#64)) (pb : fb.regs.get? .x20 = some (slotBase q b i + 448#64))
    (na : fa.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64)) (nb : fb.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (keptA : ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fa.regs.get? r = sa.regs.get? r)
    (keptB : ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fb.regs.get? r = sb.regs.get? r) :
    RoundResult p a sa baseA i excluded bucket count total bucketCount fa ∧
      RoundResult q b sb baseB i excluded bucket count total bucketCount fb := by
  have missB : slotMatches (policy q b) (candidate q b) excluded (slot q b i) = false := by
    simpa only [same.policy, same.candidate, same.slot i within] using miss
  constructor
  · apply round_skip miss ca pa na ((keptA .x22 rfl (by decide) (by decide) (by decide)).trans ta)
      ((keptA .x23 rfl (by decide) (by decide) (by decide)).trans ba)
    intro r wp wl link h17 h20 h21 h22 h23
    exact keptA r wp link h20 h21
  · apply round_skip missB cb pb nb ((keptB .x22 rfl (by decide) (by decide) (by decide)).trans tb)
      ((keptB .x23 rfl (by decide) (by decide) (by decide)).trans bb)
    intro r wp wl link h17 h20 h21 h22 h23
    exact keptB r wp link h20 h21


theorem public_scan_round {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i : Nat) (within : i < slots) (plen excluded bucket count total bucketCount : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (pra : sa.regs.get? .x24 = some plen) (prb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount)
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some count) (nb : sb.regs.get? .x21 = some count) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      RoundResult p a sa baseA i excluded bucket count total bucketCount fa ∧
      RoundResult q b sb baseB i excluded bucket count total bucketCount fb := by
  by_cases active : (view p a).byteAt (slotBase p a i + 104#64) = 0#8
  · obtain ⟨fa, fb, trace, runA, runB, curA, curB, ptrA, ptrB, numA, numB, keptA, keptB⟩ :=
      public_inactive_round ea eb same i within count ca cb pa pb na nb active
    have result := public_skip_result same i within excluded bucket count total bucketCount (slot_hit_inactive i excluded active) curA curB ptrA ptrB numA numB ta tb ba bb keptA keptB
    exact ⟨fa, fb, trace, runA, runB, result⟩
  · by_cases excludedEq : slotBase p a i = excluded
    · have exA : sa.regs.get? .x19 = some (slotBase p a i) := by simpa [excludedEq] using xa
      have exB : sb.regs.get? .x19 = some (slotBase q b i) := by simpa [← same.slotBase i, excludedEq] using xb
      obtain ⟨fa, fb, trace, runA, runB, curA, curB, ptrA, ptrB, numA, numB, keptA, keptB⟩ :=
        public_excluded_round ea eb same i within count ca cb pa pb exA exB na nb active
      have miss : slotMatches (policy p a) (candidate p a) excluded (slot p a i) = false := by
        rw [← excludedEq]
        exact slot_hit_excluded i
      have result := public_skip_result same i within excluded bucket count total bucketCount miss curA curB ptrA ptrB numA numB ta tb ba bb keptA keptB
      exact ⟨fa, fb, trace, runA, runB, result⟩
    · by_cases family : (slot p a i).endpoint.family = (candidate p a).family
      · have familySame := (slot_hit_family_bridge i).mp family
        by_cases prefixZero : Discv5.Reference.prefixEqual (slot p a i).endpoint.byte (candidate p a).byte plen.toNat = 0#64
        · obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ :=
            public_family_match_to_prefix ea eb same i within excluded ca cb pa pb xa xb ka kb active excludedEq familySame
          have ptrA := (keptA .x20 (by decide) (by decide) (by decide) (by decide)).trans pa
          have ptrB := (keptB .x20 (by decide) (by decide) (by decide) (by decide)).trans pb
          have candA := (keptA .x9 (by decide) (by decide) (by decide) (by decide)).trans ka
          have candB := (keptB .x9 (by decide) (by decide) (by decide) (by decide)).trans kb
          have prefixA := (keptA .x24 (by decide) (by decide) (by decide) (by decide)).trans pra
          have prefixB := (keptB .x24 (by decide) (by decide) (by decide) (by decide)).trans prb
          have numA := (keptA .x21 (by decide) (by decide) (by decide) (by decide)).trans na
          have numB := (keptB .x21 (by decide) (by decide) (by decide) (by decide)).trans nb
          obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, ptrA', ptrB', numA', numB', preserveA, preserveB⟩ :=
            public_prefix_mismatch_round ea eb same i within plen count bits curA curB ptrA ptrB candA candB prefixA prefixB numA numB prefixZero
          have allA : ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fa.regs.get? r = sa.regs.get? r := by
            intro r wp link h20 h21
            have pc : r ≠ .PC := by intro eq; subst r; cases wp
            have next : r ≠ .nextPC := by intro eq; subst r; cases wp
            have x5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have x6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact (preserveA r wp link h20 h21).trans (keptA r pc next x5 x6)
          have allB : ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 → r ≠ .x20 → r ≠ .x21 → fb.regs.get? r = sb.regs.get? r := by
            intro r wp link h20 h21
            have pc : r ≠ .PC := by intro eq; subst r; cases wp
            have next : r ≠ .nextPC := by intro eq; subst r; cases wp
            have x5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have x6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact (preserveB r wp link h20 h21).trans (keptB r pc next x5 x6)
          have miss := slot_hit_prefix_mismatch i excluded plen hprefix prefixZero
          have result := public_skip_result same i within excluded bucket count total bucketCount miss endA endB ptrA' ptrB' numA' numB' ta tb ba bb allA allB
          exact ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, result⟩
        · exact public_active_match_round ea eb same i within plen excluded bucket count total bucketCount bits hprefix ca cb pa pb xa xb ka kb pra prb stateA stateB ta tb ba bb wa wb na nb active excludedEq family prefixZero
      · have familyDifferent : mappedBytes (view p a) (slotBase p a i + 80#64) 8 ≠ mappedBytes (view p a) (candidateBase a + 8#64) 8 := fun h => family ((slot_hit_family_bridge i).mpr h)
        obtain ⟨fa, fb, trace, runA, runB, curA, curB, ptrA, ptrB, numA, numB, keptA, keptB⟩ :=
          public_family_mismatch_round ea eb same i within count excluded ca cb pa pb xa xb ka kb na nb active excludedEq familyDifferent
        have miss := slot_hit_family_mismatch i excluded family
        have result := public_skip_result same i within excluded bucket count total bucketCount miss curA curB ptrA ptrB numA numB ta tb ba bb keptA keptB
        exact ⟨fa, fb, trace, runA, runB, result⟩


theorem public_scan_loop {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (i n : Nat) (positive : 0 < n) (bound : i + n ≤ slots)
    (plen excluded bucket total bucketCount : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (slotBase p a i)) (pb : sb.regs.get? .x20 = some (slotBase q b i))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (pra : sa.regs.get? .x24 = some plen) (prb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some (BitVec.ofNat 64 n)) (nb : sb.regs.get? .x21 = some (BitVec.ofNat 64 n))
    (ta : sa.regs.get? .x22 = some total) (tb : sb.regs.get? .x22 = some total)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 80 fa ∧ Cursor q b baseB 80 fb ∧
      fa.regs.get? .x22 = some (scanWords p a excluded bucket i n total bucketCount).1 ∧
      fb.regs.get? .x22 = some (scanWords p a excluded bucket i n total bucketCount).1 ∧
      fa.regs.get? .x23 = some (scanWords p a excluded bucket i n total bucketCount).2 ∧
      fb.regs.get? .x23 = some (scanWords p a excluded bucket i n total bucketCount).2 ∧
      LoopKept sa fa ∧ LoopKept sb fb := by
  induction n generalizing i sa sb total bucketCount with
  | zero => omega
  | succ n ih =>
    have within : i < slots := by omega
    obtain ⟨ua, ub, trace, runA, runB, ⟨atA, ptrA, countA, totA, buckA, keptA⟩, ⟨atB, ptrB, countB, totB, buckB, keptB⟩⟩ :=
      public_scan_round ea eb same i within plen excluded bucket (BitVec.ofNat 64 (n + 1)) total bucketCount bits hprefix
        ca cb pa pb xa xb ka kb pra prb stateA stateB ta tb ba bb wa wb na nb
    rw [scan_count_decrement] at atA atB countA countB
    rw [scan_pointer_next] at ptrA ptrB
    let next := scanWordStep p a excluded bucket i total bucketCount
    have htA : ua.regs.get? .x22 = some next.1 := by
      cases h : slotMatches (policy p a) (candidate p a) excluded (slot p a i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using totA
    have hbA : ua.regs.get? .x23 = some next.2 := by
      cases h : slotMatches (policy p a) (candidate p a) excluded (slot p a i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using buckA
    have htB : ub.regs.get? .x22 = some next.1 := by
      have step := public_scan_step same i within excluded bucket total bucketCount
      cases h : slotMatches (policy q b) (candidate q b) excluded (slot q b i) <;>
        simpa only [next, step, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using totB
    have hbB : ub.regs.get? .x23 = some next.2 := by
      have step := public_scan_step same i within excluded bucket total bucketCount
      cases h : slotMatches (policy q b) (candidate q b) excluded (slot q b i) <;>
        simpa only [next, step, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using buckB
    by_cases final : n = 0
    · subst n
      change Cursor p a baseA 80 ua at atA
      change Cursor q b baseB 80 ub at atB
      refine ⟨ua, ub, trace, runA, runB, atA, atB, ?_, ?_, ?_, ?_, keptA, keptB⟩
      · simpa only [scanWords, next] using htA
      · simpa only [scanWords, next] using htB
      · simpa only [scanWords, next] using hbA
      · simpa only [scanWords, next] using hbB
    · have npos : 0 < n := by omega
      have small : n < 2^64 := by unfold slots at bound; omega
      have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro eq
        have nat := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nat
        omega
      rw [if_neg nz] at atA atB
      have exA := (keptA .x19 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans xa
      have exB := (keptB .x19 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans xb
      have candA := (keptA .x9 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ka
      have candB := (keptB .x9 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans kb
      have prefixA := (keptA .x24 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans pra
      have prefixB := (keptB .x24 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans prb
      have stA := (keptA .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateA
      have stB := (keptB .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateB
      have wantA := (keptA .x18 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wa
      have wantB := (keptB .x18 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wb
      obtain ⟨fa, fb, tail, tailA, tailB, endA, endB, endTotA, endTotB, endBuckA, endBuckB, endKeptA, endKeptB⟩ :=
        ih (i + 1) (by omega) (by omega) next.1 next.2 atA atB ptrA ptrB exA exB candA candB prefixA prefixB stA stB wantA wantB countA countB htA htB hbA hbB
      refine ⟨fa, fb, trace ++ tail, runA.append tailA, runB.append tailB, endA, endB, ?_, ?_, ?_, ?_, keptA.trans endKeptA, keptB.trans endKeptB⟩
      · simpa only [scanWords, next] using endTotA
      · simpa only [scanWords, next] using endTotB
      · simpa only [scanWords, next] using endBuckA
      · simpa only [scanWords, next] using endBuckB


theorem public_scan_reference_loop {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (tableBase p a)) (pb : sb.regs.get? .x20 = some (tableBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (pra : sa.regs.get? .x24 = some plen) (prb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some 442#64) (nb : sb.regs.get? .x21 = some 442#64)
    (ta : sa.regs.get? .x22 = some 0#64) (tb : sb.regs.get? .x22 = some 0#64)
    (ba : sa.regs.get? .x23 = some 0#64) (bb : sb.regs.get? .x23 = some 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 80 fa ∧ Cursor q b baseB 80 fb ∧
      fa.regs.get? .x22 = some (BitVec.ofNat 64 (referenceCounts p a excluded bucket).1) ∧
      fb.regs.get? .x22 = some (BitVec.ofNat 64 (referenceCounts p a excluded bucket).1) ∧
      fa.regs.get? .x23 = some (BitVec.ofNat 64 (referenceCounts p a excluded bucket).2) ∧
      fb.regs.get? .x23 = some (BitVec.ofNat 64 (referenceCounts p a excluded bucket).2) ∧
      LoopKept sa fa ∧ LoopKept sb fb := by
  have ptrA : sa.regs.get? .x20 = some (slotBase p a 0) := by simpa [slotBase] using pa
  have ptrB : sb.regs.get? .x20 = some (slotBase q b 0) := by simpa [slotBase] using pb
  obtain ⟨fa, fb, trace, runA, runB, endA, endB, totalA, totalB, bucketA, bucketB, keptA, keptB⟩ :=
    public_scan_loop ea eb same 0 slots (by decide) (by decide) plen excluded bucket 0#64 0#64 bits hprefix ca cb ptrA ptrB xa xb ka kb pra prb stateA stateB wa wb na nb ta tb ba bb
  rw [scan_words_reference_counts] at totalA totalB bucketA bucketB
  exact ⟨fa, fb, trace, runA, runB, endA, endB, totalA, totalB, bucketA, bucketB, keptA, keptB⟩


theorem select_prefix_public_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family) :
    ∃ t plen, BodyReplay base (returnPC initial) s
      ([callerEvent base 38, callerEvent base 39, callerEvent base 40, callerEvent base 41 ((stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64), callerEvent base 42, callerEvent base 43] ++
        if (candidate p initial).family = 4#64 then [] else [callerEvent base 44, callerEvent base 45, callerEvent base 46, callerEvent base 47 ((stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64)]) t ∧ Cursor p initial base 48 t ∧
      t.regs.get? .x24 = some plen ∧ (policy p initial).prefix (candidate p initial) = plen.toNat ∧
      SelectKept s t := by
  obtain ⟨u, run, atLoad, ptr, fam, kept⟩ := policy_prefix4_address_exact entry cursor state
  let plen4 := mappedBytes (view p initial) ((stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 42) .x24 plen4
  have load := read_policy_prefix4 entry atLoad ptr
  have vf : v.regs.get? .x5 = some (candidate p initial).family :=
    written_read _ _ (by decide) (by decide) (by decide) (fam.trans family)
  let w := advanceData v (sitePC base 43) .x6 4#64
  have constant := family_constant entry load.2
  have wf : w.regs.get? .x5 = some (candidate p initial).family := written_read _ _ (by decide) (by decide) (by decide) vf
  have gate := family_gate entry constant.2 _ wf (written_value _ _ (by decide))
  let f := (candidate p initial).family
  by_cases is4 : f = 4#64
  · rw [if_pos is4] at gate
    let z := advance w (sitePC base 48)
    refine ⟨z, plen4, ?_, gate.2, ?_, ?_, ?_⟩
    · dsimp [f] at is4
      simpa [z, w, v, plen4, is4, List.append_assoc] using run.append (load.1.append (constant.1.append gate.1))
    · unfold z w advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact written_value _ _ (by decide)
    · have eq : plen4 = (policy p initial).ipv4Prefix := by
        unfold plen4
        rw [show (stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x818#64 from BitVec.add_zero _]
        rfl
      exact (chosen4 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold z w v advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17
  · rw [if_neg is4] at gate
    let z := advance w (sitePC base 44)
    have zs : z.regs.get? .x25 = some (stateBase p initial) := by
      unfold z w v advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact (kept .x25 (by decide) (by decide) (by decide)).trans state
    obtain ⟨a, run6, atLoad6, ptr6, _, kept6⟩ := policy_prefix6_address_exact entry gate.2 zs
    let plen6 := mappedBytes (view p initial) ((stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64) 8
    let b := advanceData a (sitePC base 48) .x24 plen6
    have load6 := read_policy_prefix6 entry atLoad6 ptr6
    refine ⟨b, plen6, ?_, load6.2, written_value _ _ (by decide), ?_, ?_⟩
    · dsimp [f] at is4
      simpa [b, plen6, is4, List.append_assoc] using run.append (load.1.append (constant.1.append (gate.1.append (run6.append load6.1))))
    · have eq : plen6 = (policy p initial).ipv6Prefix := by
        unfold plen6
        rw [show (stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x820#64 from BitVec.add_zero _]
        rfl
      exact (chosen6 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold b advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h24]
      rw [kept6 r hpc hn h17]
      unfold advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17



theorem public_select_prefix {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 38 sa) (cb : Cursor q b baseB 38 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (famA : sa.regs.get? .x5 = some (candidate p a).family) (famB : sb.regs.get? .x5 = some (candidate q b).family) :
    ∃ fa fb trace plen, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 48 fa ∧ Cursor q b baseB 48 fb ∧ fa.regs.get? .x24 = some plen ∧ fb.regs.get? .x24 = some plen ∧
      (policy p a).prefix (candidate p a) = plen.toNat ∧ SelectKept sa fa ∧ SelectKept sb fb := by
  obtain ⟨fa, plenA, runA, curA, argA, eqA, keptA⟩ := select_prefix_public_exact ea ca stateA famA
  obtain ⟨fb, plenB, runB, curB, argB, eqB, keptB⟩ := select_prefix_public_exact eb cb stateB famB
  have plenEq : plenA = plenB := by
    apply BitVec.eq_of_toNat_eq
    rw [← eqA, ← eqB, same.policy, same.candidate]
  subst plenB
  refine ⟨fa, fb, _, plenA, runA.toReplay, ?_, curA, curB, argA, argB, eqA, keptA, keptB⟩
  simpa only [same.code, same.state, same.candidate] using runB.toReplay


theorem table_limit_public_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x22 = some count) :
    let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87
    ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 81, callerEvent base 82, callerEvent base 83, callerEvent base 84 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64), callerEvent base 85] ++ if limit = 0#64 then [] else [callerEvent base 86]) t ∧ Cursor p initial base next t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atLoad, addr, _, kept⟩ := table_limit_address_exact entry cursor state
  let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 85) .x5 limit
  have load := read_table_limit entry atLoad addr
  have hl : v.regs.get? .x5 = some limit := written_value _ _ (by decide)
  have gate := table_limit_zero_gate entry load.2 limit hl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
      v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  change ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 81, callerEvent base 82, callerEvent base 83, callerEvent base 84 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64), callerEvent base 85] ++ if limit = 0#64 then [] else [callerEvent base 86]) t ∧
    Cursor p initial base (if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87) t ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 87)
    refine ⟨t, ?_, ?_, ?_⟩
    · dsimp [limit] at zero
      simp only [BitVec.add_zero] at zero
      simpa [t, v, limit, zero, List.append_assoc] using run.append (load.1.append gate.1)
    · simpa only [if_pos zero] using gate.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 86)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
        w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have hc : w.regs.get? .x22 = some count :=
      (keepW .x22 (by decide) (by decide) (by decide) (by decide)).trans countReg
    have hl' : w.regs.get? .x5 = some limit := by
      unfold w advance
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact hl
    have compare := table_limit_compare entry gate.2 count limit hc hl'
    let t := advance w (sitePC base (if limit.toNat ≤ count.toNat then 94 else 87))
    refine ⟨t, ?_, ?_, ?_⟩
    · dsimp [limit] at zero
      simp only [BitVec.add_zero] at zero
      simpa [t, w, v, limit, zero, List.append_assoc] using run.append (load.1.append (gate.1.append compare.1))
    · simpa only [if_neg zero] using compare.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5



theorem bucket_limit_public_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x23 = some count) :
    let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93
    ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 87, callerEvent base 88, callerEvent base 89, callerEvent base 90 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64), callerEvent base 91] ++ if limit = 0#64 then [] else [callerEvent base 92]) t ∧ Cursor p initial base next t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atLoad, addr, _, kept⟩ := bucket_limit_address_exact entry cursor state
  let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 91) .x5 limit
  have load := read_bucket_limit entry atLoad addr
  have hl : v.regs.get? .x5 = some limit := written_value _ _ (by decide)
  have gate := bucket_limit_zero_gate entry load.2 limit hl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
      v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  change ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 87, callerEvent base 88, callerEvent base 89, callerEvent base 90 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64), callerEvent base 91] ++ if limit = 0#64 then [] else [callerEvent base 92]) t ∧
    Cursor p initial base (if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93) t ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 93)
    refine ⟨t, ?_, ?_, ?_⟩
    · dsimp [limit] at zero
      simp only [BitVec.add_zero] at zero
      simpa [t, v, limit, zero, List.append_assoc] using run.append (load.1.append gate.1)
    · simpa only [if_pos zero] using gate.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 92)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
        w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have hc : w.regs.get? .x23 = some count :=
      (keepW .x23 (by decide) (by decide) (by decide) (by decide)).trans countReg
    have hl' : w.regs.get? .x5 = some limit := by
      unfold w advance
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact hl
    have compare := bucket_limit_compare entry gate.2 count limit hc hl'
    let t := advance w (sitePC base (if limit.toNat ≤ count.toNat then 94 else 93))
    refine ⟨t, ?_, ?_, ?_⟩
    · dsimp [limit] at zero
      simp only [BitVec.add_zero] at zero
      simpa [t, w, v, limit, zero, List.append_assoc] using run.append (load.1.append (gate.1.append compare.1))
    · simpa only [if_neg zero] using compare.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5




set_option maxHeartbeats 100000 in
theorem public_table_limit_path {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 81 sa) (cb : Cursor q b baseB 81 sb) (count : Address)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (na : sa.regs.get? .x22 = some count) (nb : sb.regs.get? .x22 = some count) :
    let limit := mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA next fa ∧ Cursor q b baseB next fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fb.regs.get? r = sb.regs.get? r) := by
  have limitEq : mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 =
      mappedBytes (view q b) ((stateBase q b + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 := by
    have h := congrArg Policy.tableLimit same.policy
    change mappedBytes (view p a) (stateBase p a + 0x810#64) 8 = mappedBytes (view q b) (stateBase q b + 0x810#64) 8 at h
    rw [show (stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p a + 0x810#64 from BitVec.add_zero _]
    rw [show (stateBase q b + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase q b + 0x810#64 from BitVec.add_zero _]
    exact h
  obtain ⟨fa, runA, curA, keptA⟩ := table_limit_public_exact ea ca stateA count na
  obtain ⟨fb, runB, curB, keptB⟩ := table_limit_public_exact eb cb stateB count nb
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, ?_, keptA, keptB⟩
  · rw [limitEq]
    simpa only [same.code, same.state] using runB.toReplay
  · simpa only [limitEq] using curB

set_option maxHeartbeats 100000 in
theorem public_bucket_limit_path {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 87 sa) (cb : Cursor q b baseB 87 sb) (count : Address)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (na : sa.regs.get? .x23 = some count) (nb : sb.regs.get? .x23 = some count) :
    let limit := mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA next fa ∧ Cursor q b baseB next fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fb.regs.get? r = sb.regs.get? r) := by
  have limitEq : mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8 =
      mappedBytes (view q b) ((policyLoan q b).base + (0 : BitVec 12).signExtend 64) 8 := by
    have h := congrArg Policy.bucketLimit same.policy
    change mappedBytes (view p a) (stateBase p a + 0x808#64) 8 = mappedBytes (view q b) (stateBase q b + 0x808#64) 8 at h
    change mappedBytes (view p a) ((stateBase p a + 0x808#64) + (0 : BitVec 12).signExtend 64) 8 = mappedBytes (view q b) ((stateBase q b + 0x808#64) + (0 : BitVec 12).signExtend 64) 8
    rw [show (stateBase p a + 0x808#64) + (0 : BitVec 12).signExtend 64 = stateBase p a + 0x808#64 from BitVec.add_zero _]
    rw [show (stateBase q b + 0x808#64) + (0 : BitVec 12).signExtend 64 = stateBase q b + 0x808#64 from BitVec.add_zero _]
    exact h
  have addressEq : (policyLoan p a).base = (policyLoan q b).base := by simp only [policyLoan, same.state]
  obtain ⟨fa, runA, curA, keptA⟩ := bucket_limit_public_exact ea ca stateA count na
  obtain ⟨fb, runB, curB, keptB⟩ := bucket_limit_public_exact eb cb stateB count nb
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, ?_, keptA, keptB⟩
  · rw [limitEq]
    simpa only [same.code, addressEq] using runB.toReplay
  · simpa only [limitEq] using curB


theorem public_rejected_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 94 sa) (cb : Cursor q b baseB 94 sb)
    (va : sa.regs.get? .x10 = some 0#64) (vb : sb.regs.get? .x10 = some 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨fa, runA, _, pcA, _, _, _⟩ := rejected_exit_exact ea ca va
  obtain ⟨fb, runB, _, pcB, _, _, _⟩ := rejected_exit_exact eb cb vb
  refine ⟨fa, fb, _, runA.toReplay, ?_, pcA, pcB⟩
  simpa only [public_exit_trace same] using runB.toReplay

theorem public_disabled_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 93 sa) (cb : Cursor q b baseB 93 sb) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨fa, runA, _, pcA, _, _, _⟩ := disabled_exit_exact ea ca
  obtain ⟨fb, runB, _, pcB, _, _, _⟩ := disabled_exit_exact eb cb
  refine ⟨fa, fb, _, runA.toReplay, ?_, pcA, pcB⟩
  rw [public_exit_trace same]
  simpa only [same.code] using runB.toReplay


theorem public_limits_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 80 sa) (cb : Cursor q b baseB 80 sb) (count bucketCount : Address)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (na : sa.regs.get? .x22 = some count) (nb : sb.regs.get? .x22 = some count)
    (ba : sa.regs.get? .x23 = some bucketCount) (bb : sb.regs.get? .x23 = some bucketCount) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  let ua := advanceData sa (sitePC baseA 81) .x10 0#64
  let ub := advanceData sb (sitePC baseB 81) .x10 0#64
  have firstA := limit_result_default ea ca
  have firstB := limit_result_default eb cb
  have stA : ua.regs.get? .x25 = some (stateBase p a) := written_read _ _ (by decide) (by decide) (by decide) stateA
  have stB : ub.regs.get? .x25 = some (stateBase q b) := written_read _ _ (by decide) (by decide) (by decide) stateB
  have numA : ua.regs.get? .x22 = some count := written_read _ _ (by decide) (by decide) (by decide) na
  have numB : ub.regs.get? .x22 = some count := written_read _ _ (by decide) (by decide) (by decide) nb
  have buckA : ua.regs.get? .x23 = some bucketCount := written_read _ _ (by decide) (by decide) (by decide) ba
  have buckB : ub.regs.get? .x23 = some bucketCount := written_read _ _ (by decide) (by decide) (by decide) bb
  have resultA : ua.regs.get? .x10 = some 0#64 := written_value _ _ (by decide)
  have resultB : ub.regs.get? .x10 = some 0#64 := written_value _ _ (by decide)
  obtain ⟨va, vb, tableTrace, tableA, tableB, tableCurA, tableCurB, keptA, keptB⟩ :=
    public_table_limit_path ea eb same firstA.2 firstB.2 count stA stB numA numB
  have vrA := (keptA .x10 (by decide) (by decide) (by decide) (by decide)).trans resultA
  have vrB := (keptB .x10 (by decide) (by decide) (by decide) (by decide)).trans resultB
  let table := (policy p a).tableLimit
  let bucket := (policy p a).bucketLimit
  rw [show (stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p a + 0x810#64 from BitVec.add_zero _] at tableCurA tableCurB
  change Cursor p a baseA (if table = 0#64 then 87 else if table.toNat ≤ count.toNat then 94 else 87) va at tableCurA
  change Cursor q b baseB (if table = 0#64 then 87 else if table.toNat ≤ count.toNat then 94 else 87) vb at tableCurB
  rw [limit_next] at tableCurA tableCurB
  by_cases okTable : acceptsLimit table count = true
  · rw [okTable] at tableCurA tableCurB
    have vsA := (keptA .x25 (by decide) (by decide) (by decide) (by decide)).trans stA
    have vsB := (keptB .x25 (by decide) (by decide) (by decide) (by decide)).trans stB
    have vbA := (keptA .x23 (by decide) (by decide) (by decide) (by decide)).trans buckA
    have vbB := (keptB .x23 (by decide) (by decide) (by decide) (by decide)).trans buckB
    obtain ⟨wa, wb, bucketTrace, bucketRunA, bucketRunB, bucketCurA, bucketCurB, keptC, keptD⟩ :=
      public_bucket_limit_path ea eb same tableCurA tableCurB bucketCount vsA vsB vbA vbB
    rw [show (policyLoan p a).base + (0 : BitVec 12).signExtend 64 = (policyLoan p a).base from BitVec.add_zero _] at bucketCurA bucketCurB
    change Cursor p a baseA (if bucket = 0#64 then 93 else if bucket.toNat ≤ bucketCount.toNat then 94 else 93) wa at bucketCurA
    change Cursor q b baseB (if bucket = 0#64 then 93 else if bucket.toNat ≤ bucketCount.toNat then 94 else 93) wb at bucketCurB
    rw [bucket_next] at bucketCurA bucketCurB
    have wrA := (keptC .x10 (by decide) (by decide) (by decide) (by decide)).trans vrA
    have wrB := (keptD .x10 (by decide) (by decide) (by decide) (by decide)).trans vrB
    by_cases okBucket : acceptsLimit bucket bucketCount = true
    · rw [okBucket] at bucketCurA bucketCurB
      obtain ⟨fa, fb, tail, exitA, exitB, pcA, pcB⟩ := public_disabled_exit ea eb same bucketCurA bucketCurB
      refine ⟨fa, fb, [Event.caller (callerEvent baseA 80)] ++ tableTrace ++ bucketTrace ++ tail, ?_, ?_, pcA, pcB⟩
      · exact ((firstA.1.toReplay.append tableA).append bucketRunA).append exitA
      · simpa only [same.code] using ((firstB.1.toReplay.append tableB).append bucketRunB).append exitB
    · have bad : acceptsLimit bucket bucketCount = false := by cases h : acceptsLimit bucket bucketCount <;> simp_all
      rw [bad] at bucketCurA bucketCurB
      obtain ⟨fa, fb, tail, exitA, exitB, pcA, pcB⟩ := public_rejected_exit ea eb same bucketCurA bucketCurB wrA wrB
      refine ⟨fa, fb, [Event.caller (callerEvent baseA 80)] ++ tableTrace ++ bucketTrace ++ tail, ?_, ?_, pcA, pcB⟩
      · exact ((firstA.1.toReplay.append tableA).append bucketRunA).append exitA
      · simpa only [same.code] using ((firstB.1.toReplay.append tableB).append bucketRunB).append exitB
  · have bad : acceptsLimit table count = false := by cases h : acceptsLimit table count <;> simp_all
    rw [bad] at tableCurA tableCurB
    obtain ⟨fa, fb, tail, exitA, exitB, pcA, pcB⟩ := public_rejected_exit ea eb same tableCurA tableCurB vrA vrB
    refine ⟨fa, fb, [Event.caller (callerEvent baseA 80)] ++ tableTrace ++ tail, ?_, ?_, pcA, pcB⟩
    · exact (firstA.1.toReplay.append tableA).append exitA
    · simpa only [same.code] using (firstB.1.toReplay.append tableB).append exitB


theorem public_scan_reference_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p a).prefix (candidate p a) = plen.toNat)
    (ca : Cursor p a baseA 54 sa) (cb : Cursor q b baseB 54 sb)
    (pa : sa.regs.get? .x20 = some (tableBase p a)) (pb : sb.regs.get? .x20 = some (tableBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (pra : sa.regs.get? .x24 = some plen) (prb : sb.regs.get? .x24 = some plen)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (na : sa.regs.get? .x21 = some 442#64) (nb : sb.regs.get? .x21 = some 442#64)
    (ta : sa.regs.get? .x22 = some 0#64) (tb : sb.regs.get? .x22 = some 0#64)
    (ba : sa.regs.get? .x23 = some 0#64) (bb : sb.regs.get? .x23 = some 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, totalA, totalB, bucketA, bucketB, keptA, keptB⟩ :=
    public_scan_reference_loop ea eb same plen excluded bucket bits hprefix ca cb pa pb xa xb ka kb pra prb stateA stateB wa wb na nb ta tb ba bb
  have stA := (keptA .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateB
  obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_limits_exit ea eb same curA curB _ _ stA stB totalA totalB bucketA bucketB
  exact ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, pcA, pcB⟩


theorem public_family_scan_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (excluded bucket : Address) (ca : Cursor p a baseA 38 sa) (cb : Cursor q b baseB 38 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (famA : sa.regs.get? .x5 = some (candidate p a).family) (famB : sb.regs.get? .x5 = some (candidate q b).family)
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨ua, ub, pre, plen, runA, runB, curA, curB, argA, argB, prefixEq, keptA, keptB⟩ :=
    public_select_prefix ea eb same ca cb stateA stateB famA famB
  have stA := (keptA .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateB
  have exA := (keptA .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans xa
  have exB := (keptB .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans xb
  have candA := (keptA .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ka
  have candB := (keptB .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans kb
  have wantA := (keptA .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wb
  obtain ⟨va, setupA, atA, ptrA, numA, totA, buckA, plenA, keepA⟩ := scan_setup_exact ea curA stA
  obtain ⟨vb, setupB, atB, ptrB, numB, totB, buckB, plenB, keepB⟩ := scan_setup_exact eb curB stB
  have stateVA := (keepA .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stA
  have stateVB := (keepB .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stB
  have exVA := (keepA .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans exA
  have exVB := (keepB .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans exB
  have candVA := (keepA .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candA
  have candVB := (keepB .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candB
  have wantVA := (keepA .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wantA
  have wantVB := (keepB .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wantB
  have bits : plen.toNat ≤ 128 := prefixEq ▸ ea.prefixFits
  obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ :=
    public_scan_reference_exit ea eb same plen excluded bucket bits prefixEq atA atB ptrA ptrB exVA exVB candVA candVB (plenA.trans argA) (plenB.trans argB) stateVA stateVB wantVA wantVB numA numB totA totB buckA buckB
  refine ⟨fa, fb, pre ++ ([callerEvent baseA 48, callerEvent baseA 49, callerEvent baseA 50, callerEvent baseA 51, callerEvent baseA 52, callerEvent baseA 53].map Event.caller) ++ tail, ?_, ?_, pcA, pcB⟩
  · exact (runA.append setupA.toReplay).append tailA
  · simpa only [same.code] using (runB.append setupB.toReplay).append tailB


theorem public_candidate_scan_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (excluded bucket : Address) (ca : Cursor p a baseA 37 sa) (cb : Cursor q b baseB 37 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  let va := mappedBytes (view p a) (candidateBase a + (8 : BitVec 12).signExtend 64) 8
  let vb := mappedBytes (view q b) (candidateBase b + (8 : BitVec 12).signExtend 64) 8
  let ua := advanceData sa (sitePC baseA 38) .x5 va
  let ub := advanceData sb (sitePC baseB 38) .x5 vb
  have stepA := read_candidate_family ea ca ka
  have stepB := read_candidate_family eb cb kb
  have stA : ua.regs.get? .x25 = some (stateBase p a) := written_read _ _ (by decide) (by decide) (by decide) stateA
  have stB : ub.regs.get? .x25 = some (stateBase q b) := written_read _ _ (by decide) (by decide) (by decide) stateB
  have exA : ua.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) xa
  have exB : ub.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) xb
  have candA : ua.regs.get? .x9 = some (candidateBase a) := written_read _ _ (by decide) (by decide) (by decide) ka
  have candB : ub.regs.get? .x9 = some (candidateBase b) := written_read _ _ (by decide) (by decide) (by decide) kb
  have wantA : ua.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wa
  have wantB : ub.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wb
  have famA : ua.regs.get? .x5 = some (candidate p a).family := written_value _ _ (by decide)
  have famB : ub.regs.get? .x5 = some (candidate q b).family := written_value _ _ (by decide)
  obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_family_scan_exit ea eb same excluded bucket stepA.2 stepB.2 stA stB famA famB exA exB candA candB wantA wantB
  refine ⟨fa, fb, [Event.caller (callerEvent baseA 37 (candidateBase a + (8 : BitVec 12).signExtend 64))] ++ tail, ?_, ?_, pcA, pcB⟩
  · exact stepA.1.toReplay.append tailA
  · simpa only [same.code, same.candidatePointer] using stepB.1.toReplay.append tailB


theorem public_candidate_lan_call {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 35 sa) (cb : Cursor q b baseB 35 sb)
    (pa : sa.regs.get? .x10 = some (candidateBase a)) (pb : sb.regs.get? .x10 = some (candidateBase b)) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA 36 fa ∧ Cursor q b baseB 36 fb ∧
      fa.regs.get? .x10 = some (Discv5.IPLAN.reference (candidate p a).family (candidate p a).address) ∧
      fb.regs.get? .x10 = some (Discv5.IPLAN.reference (candidate q b).family (candidate q b).address) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨fa, ta, runA, keptA, memA, returnedA, resultA⟩ := candidate_lan_completed ea ca pa
  obtain ⟨fb, tb, runB, keptB, memB, returnedB, resultB⟩ := candidate_lan_completed eb cb pb
  have traceEq := candidate_lan_public_trace ea eb same ca cb pa pb runA runB
  have callA := invoke_candidate_lan ea ca
  have callB := invoke_candidate_lan eb cb
  have replayA : Replay baseA (returnPC a) (enterLAN sa baseA) (ta.map Event.lan) fa := by
    simpa using (Replay.lan callA.2.2.1 (lan_target_inside ea) runA ⟨siteAt 36, site_mem 36, returnedA⟩ (Replay.done fa))
  have replayB : Replay baseB (returnPC b) (enterLAN sb baseB) (tb.map Event.lan) fb := by
    simpa using (Replay.lan callB.2.2.1 (lan_target_inside eb) runB ⟨siteAt 36, site_mem 36, returnedB⟩ (Replay.done fb))
  have cursorA : Cursor p a baseA 36 fa := ⟨returnedA, callA.2.1.lanFrame keptA memA,
    (keptA.registers .x2 rfl).trans callA.2.2.2.2.1, by
      intro j hj k hk
      rw [memA]
      exact callA.2.2.2.2.2 j hj k hk⟩
  have cursorB : Cursor q b baseB 36 fb := ⟨returnedB, callB.2.1.lanFrame keptB memB,
    (keptB.registers .x2 rfl).trans callB.2.2.2.2.1, by
      intro j hj k hk
      rw [memB]
      exact callB.2.2.2.2.2 j hj k hk⟩
  rw [candidate_lan_reference ea ca] at resultA
  rw [candidate_lan_reference eb cb] at resultB
  refine ⟨fa, fb, _, callA.1.toReplay.append replayA, ?_, cursorA, cursorB, resultA, resultB, ?_, ?_⟩
  · simpa only [same.code, traceEq] using callB.1.toReplay.append replayB
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [keptA.registers r untouched]
    unfold enterLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [keptB.registers r untouched]
    unfold enterLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] | rw [read_put_other _ _ _ _ notLink]


theorem public_candidate_lan_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (excluded bucket : Address) (ca : Cursor p a baseA 35 sa) (cb : Cursor q b baseB 35 sb)
    (pa : sa.regs.get? .x10 = some (candidateBase a)) (pb : sb.regs.get? .x10 = some (candidateBase b))
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, valA, valB, keptA, keptB⟩ :=
    public_candidate_lan_call ea eb same ca cb pa pb
  let value := Discv5.IPLAN.reference (candidate p a).family (candidate p a).address
  have valueB : ub.regs.get? .x10 = some value := by simpa only [value, same.candidate] using valB
  have gateA := candidate_lan_result_gate ea curA value valA
  have gateB := candidate_lan_result_gate eb curB value valueB
  by_cases zero : value = 0#64
  · rw [if_pos zero] at gateA gateB
    let va := advance ua (sitePC baseA 37)
    let vb := advance ub (sitePC baseB 37)
    have preserveA (r : Register) (wp : Discv5.IPLAN.RISCV64.writable r = false) (link : r ≠ .x1) : va.regs.get? r = sa.regs.get? r := by
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      unfold va advance
      rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]
      exact keptA r wp link
    have preserveB (r : Register) (wp : Discv5.IPLAN.RISCV64.writable r = false) (link : r ≠ .x1) : vb.regs.get? r = sb.regs.get? r := by
      have pc : r ≠ .PC := by intro eq; subst r; cases wp
      have next : r ≠ .nextPC := by intro eq; subst r; cases wp
      unfold vb advance
      rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]
      exact keptB r wp link
    have stA := (preserveA .x25 rfl (by decide)).trans stateA
    have stB := (preserveB .x25 rfl (by decide)).trans stateB
    have exA := (preserveA .x19 rfl (by decide)).trans xa
    have exB := (preserveB .x19 rfl (by decide)).trans xb
    have candA := (preserveA .x9 rfl (by decide)).trans ka
    have candB := (preserveB .x9 rfl (by decide)).trans kb
    have wantA := (preserveA .x18 rfl (by decide)).trans wa
    have wantB := (preserveB .x18 rfl (by decide)).trans wb
    obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_candidate_scan_exit ea eb same excluded bucket gateA.2 gateB.2 stA stB exA exB candA candB wantA wantB
    refine ⟨fa, fb, pre ++ [Event.caller (callerEvent baseA 36)] ++ tail, ?_, ?_, pcA, pcB⟩
    · simpa only [List.map_cons, List.map_nil, List.append_assoc] using runA.append (gateA.1.toReplay.append tailA)
    · simpa only [same.code, List.map_cons, List.map_nil, List.append_assoc] using runB.append (gateB.1.toReplay.append tailB)
  · rw [if_neg zero] at gateA gateB
    obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_disabled_exit ea eb same gateA.2 gateB.2
    refine ⟨fa, fb, pre ++ [Event.caller (callerEvent baseA 36)] ++ tail, ?_, ?_, pcA, pcB⟩
    · simpa only [List.map_cons, List.map_nil, List.append_assoc] using runA.append (gateA.1.toReplay.append tailA)
    · simpa only [same.code, List.map_cons, List.map_nil, List.append_assoc] using runB.append (gateB.1.toReplay.append tailB)


theorem lan_policy_gate_public_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    let value := mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 29, callerEvent base 30, callerEvent base 31,
      callerEvent base 32 ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64), callerEvent base 33] t ∧
      Cursor p initial base (if value = 0#64 then 34 else 37) t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atLoad, ptr, _, kept⟩ := policy_lan_address_exact entry cursor state
  let value := mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 33) .x5 value
  have load := read_policy_lan entry atLoad ptr
  have gate := lan_policy_gate entry load.2 value (written_value _ _ (by decide))
  let t := advance v (sitePC base (if value = 0#64 then 34 else 37))
  refine ⟨t, run.append (load.1.append gate.1), gate.2, ?_⟩
  intro r pc next h17 h5
  unfold t v advance advanceData
  repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ next] | rw [read_put_other _ _ _ _ h5]
  exact kept r pc next h17

theorem public_lan_policy_gate {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ca : Cursor p a baseA 29 sa) (cb : Cursor q b baseB 29 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b)) :
    let value := mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      Cursor p a baseA (if value = 0#64 then 34 else 37) fa ∧ Cursor q b baseB (if value = 0#64 then 34 else 37) fb ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fa.regs.get? r = sa.regs.get? r) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → fb.regs.get? r = sb.regs.get? r) := by
  obtain ⟨fa, runA, curA, keptA⟩ := lan_policy_gate_public_exact ea ca stateA
  obtain ⟨fb, runB, curB, keptB⟩ := lan_policy_gate_public_exact eb cb stateB
  have zeroEq := public_lan_policy_zero same
  have nextEq : (if mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 then (34 : Index) else 37) =
      (if mappedBytes (view q b) ((stateBase q b + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64 then (34 : Index) else 37) := by
    by_cases h : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
    · rw [if_pos h, if_pos (zeroEq.mp h)]
    · rw [if_neg h, if_neg (fun z => h (zeroEq.mpr z))]
  refine ⟨fa, fb, _, runA.toReplay, ?_, curA, ?_, keptA, keptB⟩
  · simpa only [same.code, same.state] using runB.toReplay
  · simpa only [nextEq] using curB


theorem public_lan_policy_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (excluded bucket : Address) (ca : Cursor p a baseA 29 sa) (cb : Cursor q b baseB 29 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨ua, ub, pre, runA, runB, curA, curB, keptA, keptB⟩ := public_lan_policy_gate ea eb same ca cb stateA stateB
  have stA := (keptA .x25 (by decide) (by decide) (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 (by decide) (by decide) (by decide) (by decide)).trans stateB
  have exA := (keptA .x19 (by decide) (by decide) (by decide) (by decide)).trans xa
  have exB := (keptB .x19 (by decide) (by decide) (by decide) (by decide)).trans xb
  have candA := (keptA .x9 (by decide) (by decide) (by decide) (by decide)).trans ka
  have candB := (keptB .x9 (by decide) (by decide) (by decide) (by decide)).trans kb
  have wantA := (keptA .x18 (by decide) (by decide) (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide) (by decide) (by decide)).trans wb
  by_cases zero : mappedBytes (view p a) ((stateBase p a + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
  · rw [if_pos zero] at curA curB
    let va := advanceData ua (sitePC baseA 35) .x10 (candidateBase a)
    let vb := advanceData ub (sitePC baseB 35) .x10 (candidateBase b)
    have argA := candidate_argument ea curA candA
    have argB := candidate_argument eb curB candB
    have stVA : va.regs.get? .x25 = some (stateBase p a) := written_read _ _ (by decide) (by decide) (by decide) stA
    have stVB : vb.regs.get? .x25 = some (stateBase q b) := written_read _ _ (by decide) (by decide) (by decide) stB
    have exVA : va.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) exA
    have exVB : vb.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) exB
    have candVA : va.regs.get? .x9 = some (candidateBase a) := written_read _ _ (by decide) (by decide) (by decide) candA
    have candVB : vb.regs.get? .x9 = some (candidateBase b) := written_read _ _ (by decide) (by decide) (by decide) candB
    have wantVA : va.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wantA
    have wantVB : vb.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wantB
    obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_candidate_lan_exit ea eb same excluded bucket argA.2 argB.2 (written_value _ _ (by decide)) (written_value _ _ (by decide)) stVA stVB exVA exVB candVA candVB wantVA wantVB
    refine ⟨fa, fb, pre ++ [Event.caller (callerEvent baseA 34)] ++ tail, ?_, ?_, pcA, pcB⟩
    · simpa only [List.map_cons, List.map_nil, List.append_assoc] using runA.append (argA.1.toReplay.append tailA)
    · simpa only [same.code, List.map_cons, List.map_nil, List.append_assoc] using runB.append (argB.1.toReplay.append tailB)
  · rw [if_neg zero] at curA curB
    obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_candidate_scan_exit ea eb same excluded bucket curA curB stA stB exA exB candA candB wantA wantB
    exact ⟨fa, fb, pre ++ tail, runA.append tailA, runB.append tailB, pcA, pcB⟩


theorem policy_enabled_to_lan_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (enabled : mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    ∃ t, BodyReplay base (returnPC initial) s
      [callerEvent base 19, callerEvent base 20, callerEvent base 21,
       callerEvent base 22 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64), callerEvent base 23, callerEvent base 24, callerEvent base 25,
       callerEvent base 26 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64), callerEvent base 27, callerEvent base 28] t ∧
      Cursor p initial base 29 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → r ≠ .x6 → t.regs.get? r = s.regs.get? r := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  obtain ⟨u, runU, curU, ptrU, stateU, keptU⟩ := policy_address_exact entry cursor state
  let v := advanceData u (sitePC base 23) .x5 a
  have stepV := read_policy_first entry curU ptrU
  have stateV : v.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) stateU
  obtain ⟨w, runW, curW, ptrW, firstW, keptW⟩ := policy_second_address_exact entry stepV.2 stateV
  let x := advanceData w (sitePC base 27) .x6 b
  have stepX := read_policy_second entry curW ptrW
  have firstX : x.regs.get? .x5 = some a := written_read _ _ (by decide) (by decide) (by decide) (firstW.trans (written_value _ _ (by decide)))
  let y := advanceData x (sitePC base 28) .x5 (a ||| b)
  have stepY := combine_limits entry stepX.2 a b firstX (written_value _ _ (by decide))
  have gate := policy_gate entry stepY.2 (a ||| b) (written_value _ _ (by decide))
  rw [if_neg enabled] at gate
  let z := advance y (sitePC base 29)
  refine ⟨z, runU.append (stepV.1.append (runW.append (stepX.1.append (stepY.1.append gate.1)))), gate.2, ?_⟩
  intro r pc next h17 h5 h6
  unfold z y x advance advanceData
  repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ next] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h6]
  rw [keptW r pc next h17]
  unfold advanceData
  repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ next] | rw [read_put_other _ _ _ _ h5]
  exact keptU r pc next h17


theorem public_enabled_policy_exit {p q : Placement} {a b sa sb : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (excluded bucket : Address) (ca : Cursor p a baseA 19 sa) (cb : Cursor q b baseB 19 sb)
    (stateA : sa.regs.get? .x25 = some (stateBase p a)) (stateB : sb.regs.get? .x25 = some (stateBase q b))
    (xa : sa.regs.get? .x19 = some excluded) (xb : sb.regs.get? .x19 = some excluded)
    (ka : sa.regs.get? .x9 = some (candidateBase a)) (kb : sb.regs.get? .x9 = some (candidateBase b))
    (wa : sa.regs.get? .x18 = some bucket) (wb : sb.regs.get? .x18 = some bucket)
    (enabled : mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) sa trace fa ∧ Replay baseB (returnPC b) sb trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  have enabledB : mappedBytes (view q b) ((policyLoan q b).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view q b) ((stateBase q b + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64 := by
    intro zeroB
    have policyZero : (policy q b).bucketLimit ||| (policy q b).tableLimit = 0#64 := by simpa [policy, policyLoan] using zeroB
    rw [← same.policy] at policyZero
    apply enabled
    simpa [policy, policyLoan] using policyZero
  obtain ⟨ua, runA, curA, keptA⟩ := policy_enabled_to_lan_exact ea ca stateA enabled
  obtain ⟨ub, runB, curB, keptB⟩ := policy_enabled_to_lan_exact eb cb stateB enabledB
  have stA := (keptA .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateA
  have stB := (keptB .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stateB
  have exA := (keptA .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans xa
  have exB := (keptB .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans xb
  have candA := (keptA .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ka
  have candB := (keptB .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans kb
  have wantA := (keptA .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wa
  have wantB := (keptB .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wb
  obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_lan_policy_exit ea eb same excluded bucket curA curB stA stB exA exB candA candB wantA wantB
  refine ⟨fa, fb, ([callerEvent baseA 19, callerEvent baseA 20, callerEvent baseA 21,
       callerEvent baseA 22 ((policyLoan p a).base + (0 : BitVec 12).signExtend 64), callerEvent baseA 23, callerEvent baseA 24, callerEvent baseA 25,
       callerEvent baseA 26 ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64), callerEvent baseA 27, callerEvent baseA 28].map Event.caller) ++ tail, ?_, ?_, pcA, pcB⟩
  · exact runA.toReplay.append tailA
  · simpa only [same.code, policyLoan, same.state] using runB.toReplay.append tailB


theorem public_enabled_full_run {p q : Placement} {a b : Machine} {baseA baseB : Address}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (enabled : mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    ∃ fa fb trace, Replay baseA (returnPC a) a trace fa ∧ Replay baseB (returnPC b) b trace fb ∧
      fa.regs.get? .PC = some (returnPC a) ∧ fb.regs.get? .PC = some (returnPC b) := by
  obtain ⟨ua, saveA, curA, ctxA, candA, wantA, exA⟩ := save_arguments_exact ea
  obtain ⟨ub, saveB, curB, ctxB, candB, wantB, exB⟩ := save_arguments_exact eb
  let va := advanceData ua (sitePC baseA 19) .x25 (stateBase p a)
  let vb := advanceData ub (sitePC baseB 19) .x25 (stateBase q b)
  have loadA := read_context ea curA ctxA
  have loadB := read_context eb curB ctxB
  have stA : va.regs.get? .x25 = some (stateBase p a) := written_value _ _ (by decide)
  have stB : vb.regs.get? .x25 = some (stateBase q b) := written_value _ _ (by decide)
  have ca : va.regs.get? .x9 = some (candidateBase a) := written_read _ _ (by decide) (by decide) (by decide) (candA.trans ea.candidateReg)
  have cb : vb.regs.get? .x9 = some (candidateBase b) := written_read _ _ (by decide) (by decide) (by decide) (candB.trans eb.candidateReg)
  have wa : va.regs.get? .x18 = some ((a.regs.get? .x12).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (wantA.trans ea.bucketReg)
  have wb : vb.regs.get? .x18 = some ((a.regs.get? .x12).getD 0) := by
    rw [same.bucket]
    exact written_read _ _ (by decide) (by decide) (by decide) (wantB.trans eb.bucketReg)
  have xa : va.regs.get? .x19 = some ((a.regs.get? .x13).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (exA.trans ea.excludeReg)
  have xb : vb.regs.get? .x19 = some ((a.regs.get? .x13).getD 0) := by
    rw [same.excluded]
    exact written_read _ _ (by decide) (by decide) (by decide) (exB.trans eb.excludeReg)
  obtain ⟨fa, fb, tail, tailA, tailB, pcA, pcB⟩ := public_enabled_policy_exit ea eb same _ _ loadA.2 loadB.2 stA stB xa xb ca cb wa wb enabled
  let pre := ([observed a baseA (siteAt 0)] ++ spillTrace p a baseA 13 (by decide)).map Event.caller
  let middle := ([callerEvent baseA 14, callerEvent baseA 15, callerEvent baseA 16, callerEvent baseA 17, callerEvent baseA 18 (context a)].map Event.caller)
  refine ⟨fa, fb, pre ++ middle ++ tail, ?_, ?_, pcA, pcB⟩
  · simpa only [pre, middle, List.map_append, List.map_cons, List.map_nil, List.append_assoc] using
      (entry_path ea).toReplay.append (saveA.toReplay.append (loadA.1.toReplay.append tailA))
  · have prologue := public_entry_trace same
    rw [show pre = ([observed b baseB (siteAt 0)] ++ spillTrace q b baseB 13 (by decide)).map Event.caller from congrArg (List.map Event.caller) prologue]
    simpa only [middle, same.code, same.context, List.map_cons, List.map_nil, List.append_assoc] using
      (entry_path eb).toReplay.append (saveB.toReplay.append (loadB.1.toReplay.append tailB))

theorem completed_public_trace {p q : Placement} {a b af bf : Machine} {baseA baseB : Address} {ta tb : List Event}
    (ea : Entry p a baseA) (eb : Entry q b baseB) (same : PublicEq p q a b baseA baseB)
    (ra : Replay baseA (returnPC a) a ta af) (rb : Replay baseB (returnPC b) b tb bf)
    (ca : af.regs.get? .PC = some (returnPC a)) (cb : bf.regs.get? .PC = some (returnPC b)) : ta = tb := by
  by_cases zero : mappedBytes (view p a) ((policyLoan p a).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p a) ((stateBase p a + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
  · exact completed_public_disabled_trace ea eb same zero ra rb ca cb
  · obtain ⟨fa, fb, trace, runA, runB, pcA, pcB⟩ := public_enabled_full_run ea eb same zero
    exact (ra.unique ea runA ca pcA).2.trans (rb.unique eb runB cb pcB).2.symm

end Discv5.IPFits.RISCV64
