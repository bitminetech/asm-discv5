import Proofs.Discv5ENREndpointX86_64Output

namespace Discv5.ENREndpoint.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option Elab.async false
set_option linter.unusedSimpArgs false

theorem expected_bound (r : RecordFields) : (route r).length ≤ 32 := by
  cases f4 : route4 r <;> cases f6 : route6 r <;>
    cases specific : r.presence[3] <;> cases inherit : r.presence[1] <;>
    by_cases v4 : r.port4 = 0#64 <;> by_cases v6 : r.port6 = 0#64 <;>
    simp [route, tail6, portTail, reject6, f4, f6, specific, inherit, v4, v6]

private theorem siteExtent : ∀ i : Site, offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length := by
  decide +kernel

private theorem inputGranted {g : Grants} {s : Cpu} (entry : Entry g s) (off n : Nat)
    (lo : 80 ≤ off) (hi : off + n ≤ 128) (i : Nat) (valid : i < n) :
    let a := source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    ((input s).Contains a ∨ (stack s).Contains a) ∧ canonical a = true ∧ g.readable a :=
  let inside := inputSpan entry lo hi i valid
  ⟨Or.inl inside, entry.inputGrant _ inside⟩

private theorem stackGranted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Nat) (valid : i < 8) :
    let a := s.regs.rsp + BitVec.ofNat 64 i
    ((input s).Contains a ∨ (stack s).Contains a) ∧ canonical a = true ∧ g.readable a :=
  let inside := region_offset (stack s) entry.stackValid i valid
  ⟨Or.inr inside, entry.stackGrant _ inside⟩

private theorem outputGranted {g : Grants} {s : Cpu} (entry : Entry g s) (off n : Nat)
    (fit : off + n ≤ 32) (i : Nat) (valid : i < n) :
    let a := destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    (output s).Contains a ∧ canonical a = true ∧ g.writable a :=
  let inside := outputSpan entry fit i valid
  ⟨inside, entry.outputGrant _ inside⟩

theorem event_granted {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    Granted g s (observationAt s i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fits
    change j < (instructionAt i).len at fits
    change (code s).Contains (sitePC s.rip i + BitVec.ofNat 64 j) ∧
      canonical (sitePC s.rip i + BitVec.ofNat 64 j) = true ∧ g.executable (sitePC s.rip i + BitVec.ofNat 64 j)
    have span : (code s).Contains (sitePC s.rip i + BitVec.ofNat 64 j) := by
      unfold sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact region_offset (code s) entry.codeValid _ (by
        change offsets[i.val]! + j < Image.x86_64.length
        have bound := siteExtent i
        omega)
    exact ⟨span, entry.codeGrant _ span⟩
  · intro a n actual
    change (match i.val with
      | 5 => some (source s + 120#64, 8)
      | 10 | 25 => some (source s + 88#64, 8)
      | 15 => some (source s + 80#64, 4)
      | 27 => some (source s + 112#64, 8)
      | 32 => some (source s + 96#64, 8)
      | 34 => some (source s + 104#64, 8)
      | 18 | 37 | 38 => some (s.regs.rsp, 8)
      | _ => none) = some (a, n) at actual
    split at actual
    all_goals try contradiction
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj actual)
    · exact inputGranted entry 120 8 (by decide) (by decide)
    · exact inputGranted entry 88 8 (by decide) (by decide)
    · exact inputGranted entry 88 8 (by decide) (by decide)
    · exact inputGranted entry 80 4 (by decide) (by decide)
    · exact inputGranted entry 112 8 (by decide) (by decide)
    · exact inputGranted entry 96 8 (by decide) (by decide)
    · exact inputGranted entry 104 8 (by decide) (by decide)
    all_goals exact stackGranted entry
  · intro a n actual
    change (match i.val with
      | 1 | 13 | 30 => some (destination s, 8)
      | 2 | 14 | 31 => some (destination s + 8#64, 8)
      | 3 | 33 => some (destination s + 16#64, 8)
      | 4 | 35 => some (destination s + 24#64, 8)
      | 16 => some (destination s + 16#64, 4)
      | _ => none) = some (a, n) at actual
    split at actual
    all_goals try contradiction
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj actual)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        using outputGranted entry 0 8 (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        using outputGranted entry 0 8 (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        using outputGranted entry 0 8 (by decide)
    · exact outputGranted entry 8 8 (by decide)
    · exact outputGranted entry 8 8 (by decide)
    · exact outputGranted entry 8 8 (by decide)
    · exact outputGranted entry 16 8 (by decide)
    · exact outputGranted entry 16 8 (by decide)
    · exact outputGranted entry 24 8 (by decide)
    · exact outputGranted entry 24 8 (by decide)
    · exact outputGranted entry 16 4 (by decide)

def fullTrace (s : Cpu) : List Observation :=
  (route (fields s.mem (source s))).map (observationAt s)

def Run (s t : Cpu) : Prop :=
  Completed s t (fullTrace s) ∧ Frame s t.mem ∧ kept t = kept s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    (t.regs.rax, readEndpoint t.mem (destination s)) = reference (fields s.mem (source s))

theorem verified_run {g : Grants} {s : Cpu} (entry : Entry g s) : ∃ t, Run s t := by
  obtain ⟨t, steps, finished⟩ := native_enr entry
  refine ⟨t, ⟨steps, finished.pc, finished.live⟩, finished.frame, finished.kept, finished.stack, ?_⟩
  rw [finished.result, finished.memory, rendered_reference]

theorem expected_completed {g : Grants} {s t : Cpu} {events : List Observation} (entry : Entry g s)
    (execution : Completed s t events) : Run s t ∧ events = fullTrace s := by
  obtain ⟨c, run⟩ := verified_run entry
  obtain ⟨rfl, events⟩ := execution.1.unique run.1.1 execution.2.1 run.1.2.1
  exact ⟨run, events⟩

theorem public_trace {a b : Cpu} (pub : PublicEq a b) : fullTrace a = fullTrace b := by
  unfold fullTrace
  have routeEq : route (fields a.mem (source a)) = route (fields b.mem (source b)) := by
    unfold route tail6 portTail reject6
    rw [pub.layout4, pub.layout6, pub.specific6, pub.inherit4]
    by_cases h4 : (fields a.mem (source a)).port4 = 0#64
    · have k4 := pub.nonzero4.mp h4
      by_cases h6 : (fields a.mem (source a)).port6 = 0#64
      · simp only [if_pos h4, if_pos k4, if_pos h6, if_pos (pub.nonzero6.mp h6)]
      · simp only [if_pos h4, if_pos k4, if_neg h6, if_neg (fun h => h6 (pub.nonzero6.mpr h))]
    · have k4 : (fields b.mem (source b)).port4 ≠ 0#64 := fun h => h4 (pub.nonzero4.mpr h)
      by_cases h6 : (fields a.mem (source a)).port6 = 0#64
      · simp only [if_neg h4, if_neg k4, if_pos h6, if_pos (pub.nonzero6.mp h6)]
      · simp only [if_neg h4, if_neg k4, if_neg h6, if_neg (fun h => h6 (pub.nonzero6.mpr h))]
  rw [routeEq]
  apply List.map_inj_left.mpr
  intro i _
  unfold observationAt
  simp only [pub.pc, pub.pointer, pub.target, pub.stack]

end Discv5.ENREndpoint.X86_64
