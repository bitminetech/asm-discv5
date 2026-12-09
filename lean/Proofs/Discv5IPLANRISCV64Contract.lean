import Proofs.Discv5IPLANRISCV64PartialReplay
import Proofs.Discv5IPLANRISCV64Paths
import Requirements.Discv5IPLANRISCV64

namespace Discv5.IPLAN.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option linter.unusedSimpArgs false

private theorem ordered_offsets : (sites.map Site.offset).Pairwise (· < ·) := by decide +kernel

theorem site_for {s : Site} (h : s ∈ sites) : ∃ i : Slot, siteAt i = s := by
  obtain ⟨i, fits, eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, fits⟩, eq⟩

private theorem slot_eq {i j : Slot} (eq : (siteAt i).offset = (siteAt j).offset) : i = j := by
  have grow (a b : Slot) (ordered : a.val < b.val) : (siteAt a).offset < (siteAt b).offset := by
    have mono := List.pairwise_iff_getElem.mp ordered_offsets
      a.val b.val (show a.val < (sites.map Site.offset).length from a.isLt)
      (show b.val < (sites.map Site.offset).length from b.isLt) ordered
    simpa only [List.getElem_map, siteAt] using mono
  apply Fin.ext
  by_cases equal : i.val = j.val
  · exact equal
  · rcases Nat.lt_or_gt_of_ne equal with lt | gt
    · exact ((Nat.ne_of_lt (grow i j lt)) eq).elim
    · exact ((Nat.ne_of_lt (grow j i gt)) eq.symm).elim

theorem same_site {base : Address} {a b : Site}
    (left : a ∈ sites) (right : b ∈ sites)
    (atPC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  obtain ⟨i, rfl⟩ := site_for left
  obtain ⟨j, rfl⟩ := site_for right
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp atPC)
  have li : (siteAt i).offset < 2 ^ 64 := Nat.lt_trans (site_offset i) (by decide)
  have lj : (siteAt j).offset < 2 ^ 64 := Nat.lt_trans (site_offset j) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] at offset
  exact congrArg siteAt (slot_eq offset)

theorem Replay.prefix {base stop : Address} {s t u : Machine} {complete head : List Observation}
    (all : Replay base stop s complete t) (returned : t.regs.get? .PC = some stop)
    (someSteps : Replay base stop s head u) :
    ∃ tail, complete = head ++ tail ∧ Replay base stop u tail t := by
  induction all generalizing u head with
  | done =>
    cases someSteps with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ _ _ inside _ _ _ _ => exact (inside (by simp [pc, returned])).elim
  | next i member atPC running fetched decoded retired rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .next i member atPC running fetched decoded retired rest⟩
    | next j member' atPC' _ _ _ retired' rest' =>
      cases same_site member member' (Option.some.inj (atPC.symm.trans atPC'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem Replay.unique {s t u : Machine} {base stop : Address} {left right : List Observation}
    (a : Replay base stop s left t) (b : Replay base stop s right u)
    (ta : t.regs.get? .PC = some stop) (tb : u.regs.get? .PC = some stop) :
    t = u ∧ left = right := by
  obtain ⟨tail, order, suffix⟩ := a.prefix ta b
  cases suffix with
  | done => exact ⟨rfl, by simpa using order⟩
  | next _ _ _ running _ _ _ _ => exact (running (by simp [pc, tb])).elim

def dataOffsets : List (Nat × Nat) := [(8,8), (16,8), (24,8), (16,1), (17,1), (28,1), (29,1)]

private theorem quiet_reads (ids : List Slot) :
    (quiet ids).filterMap Footprint.read = [] := by
  induction ids <;> simp_all [quiet]

private theorem no_unleased_reads (p f : Address) (a : AddressBytes) (e : Footprint)
    (inTrace : e ∈ expectedEvents p f a) (address : Address) (width : Nat)
    (read : e.read = some (address, width)) :
    ∃ off, (off, width) ∈ dataOffsets ∧ address = p + BitVec.ofNat 64 off := by
  have seen := List.mem_filterMap.mpr ⟨e, inTrace, read⟩
  change (address, width) ∈ (expectedEvents p f a).filterMap Footprint.read at seen
  let spans : List (Address × Nat) := dataOffsets.map fun (off, w) => (p + BitVec.ofNat 64 off, w)
  have normalized : (address, width) ∈ spans := by
    simp only [expectedEvents, v4Events, v6Events, v6NonzeroEvents, v6ZeroEvents] at seen
    repeat' split at seen
    all_goals
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, quiet_reads, List.nil_append,
        List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
      simp only [spans, dataOffsets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
        show (16 + 1 : Nat) = 17 from rfl, show (16 + 8 : Nat) = 24 from rfl,
        show (16 + 12 : Nat) = 28 from rfl, show (16 + (12 + 1) : Nat) = 29 from rfl,
        show (28 + 1 : Nat) = 29 from rfl] at seen
      grind only
  obtain ⟨⟨off, n⟩, member, equal⟩ := List.mem_map.mp normalized
  obtain ⟨addressEq, rfl⟩ := Prod.mk.inj equal
  exact ⟨off, member, addressEq.symm⟩

private theorem bounds (off width : Nat) (member : (off, width) ∈ dataOffsets) :
    8 ≤ off ∧ off + width ≤ 32 ∧ (width = 1 ∨ width = 8) ∧ (width = 8 → off % 8 = 0) := by
  exact (by decide +kernel : ∀ pair ∈ dataOffsets,
    8 ≤ pair.1 ∧ pair.1 + pair.2 ≤ 32 ∧ (pair.2 = 1 ∨ pair.2 = 8) ∧
      (pair.2 = 8 → pair.1 % 8 = 0)) (off, width) member

private theorem input_read {place : Placement} {s : Machine} (entry : Entry place s)
    {off width : Nat} (h : (off, width) ∈ dataOffsets) :
    Span (input (endpoint s)) (endpoint s + BitVec.ofNat 64 off) width ∧
      (width = 8 → (endpoint s + BitVec.ofNat 64 off).toNat % 8 = 0) := by
  obtain ⟨start, endFits, size, aligned⟩ := bounds off width h
  have epFits : (endpoint s).toNat + 32 ≤ 2^64 := entry.endpointExtent
  have small : off < 2^64 := by omega
  have atInput : (endpoint s + 8#64).toNat = (endpoint s).toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (endpoint s).toNat + 8 < 2^64; omega)
  have inputFits : (input (endpoint s)).Valid := by
    change (endpoint s + 8#64).toNat + 24 ≤ 2^64
    omega
  refine ⟨?_, ?_⟩
  · have position : endpoint s + BitVec.ofNat 64 off =
        (input (endpoint s)).base + BitVec.ofNat 64 (off - 8) := by
      change endpoint s + BitVec.ofNat 64 off = endpoint s + 8#64 + BitVec.ofNat 64 (off - 8)
      rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      have eq : 8 + (off - 8) = off := by omega
      rw [eq]
    rw [position]
    exact region_span inputFits (by change off - 8 + width ≤ 24; omega)
  · intro word
    have alignedBase := entry.endpointAlignment
    have divisible := aligned word
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega

theorem expected_granted {place : Placement} {s : Machine} (entry : Entry place s)
    {e : Footprint}
    (member : e ∈ expectedEvents (endpoint s) (family place.mapping (endpoint s))
      (address place.mapping (endpoint s))) : ReadGranted (endpoint s) e.read := by
  intro a w read
  obtain ⟨off, observed, rfl⟩ := no_unleased_reads _ _ _ e member a w read
  exact input_read entry observed

theorem observations_granted {place : Placement} {s : Machine} (entry : Entry place s)
    {e : Observation}
    (member : e ∈ (expectedEvents (endpoint s) (family place.mapping (endpoint s))
      (address place.mapping (endpoint s))).map (observationAt (pc s))) :
    Granted place s e := by
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  refine ⟨?_, ?_⟩
  · intro group fetch i inside
    have span := covered_granules entry.width entry.alignment (site_geometry slot.slot) fetch
    exact ⟨span i inside, entry.boundary.executeGrant _ (span i inside)⟩
  · intro a width read
    obtain ⟨off, observed, rfl⟩ := no_unleased_reads _ _ _ slot present a width read
    have allowed := input_read entry observed
    exact ⟨(bounds off width observed).2.2.1, allowed.2, fun i inside =>
      ⟨allowed.1 i inside, entry.boundary.readGrant _ (allowed.1 i inside)⟩⟩

theorem Entry.environment {place : Placement} {s : Machine} (entry : Entry place s) :
    Environment place (pc s) (endpoint s) (link s) s :=
  ⟨entry.boundary, entry.image, entry.width, entry.alignment, entry.returnAligned, entry.returnOutside⟩

def programEvents (place : Placement) (s : Machine) : List Footprint :=
  expectedEvents (endpoint s) (family place.mapping (endpoint s)) (address place.mapping (endpoint s))

def programTrace (place : Placement) (s : Machine) : List Observation :=
  (programEvents place s).map (observationAt (pc s))

private theorem eval_size (m : LinuxMapping) (fuel : Nat) :
    ∀ i rf out, eval m fuel i rf = some out → out.events.length ≤ fuel := by
  induction fuel with
  | zero =>
    intro i rf out h
    simp [eval] at h
  | succ fuel ih =>
    intro i rf out h
    cases edge : successor i rf with
    | none =>
      simp only [eval, edge, Option.some.injEq] at h
      rw [← h]
      simp
    | some j =>
      simp only [eval, edge] at h
      obtain ⟨next, result, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      exact ih _ _ _ result

structure VerifiedRun (place : Placement) (s t : Machine) : Prop where
  script : PartialScript place (pc s) (endpoint s) (link s) s s (programEvents place s) t
  returned : t.regs.get? .PC = some (link s)
  value : t.regs.get? .x10 = some (reference (family place.mapping (endpoint s)) (address place.mapping (endpoint s)))
  kept : Kept s t
  memory : t.mem = s.mem
  bounded : (programTrace place s).length ≤ 33

theorem VerifiedRun.completed {place : Placement} {s t : Machine} (result : VerifiedRun place s t) :
    Completed s t (programTrace place s) := ⟨result.script.replay, result.returned⟩

theorem run_verified {place : Placement} {s : Machine} (entry : Entry place s) :
    ∃ t, VerifiedRun place s t := by
  let rf : Registers := fun r => (r.read s).getD 0
  have zero : rf .zero = 0#64 := rfl
  have pointer : rf .a0 = endpoint s := by simp [rf, GPR.read, entry.pointerReg]
  have linkEq : rf .ra = link s := by simp [rf, GPR.read, entry.linkReg]
  have known : AgreesOn s rf [.zero, .ra, .a0] := by
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rfl
    · simp [rf, GPR.read, entry.linkReg]
    · simp [rf, GPR.read, entry.pointerReg]
  have valid : family place.mapping (rf .a0) = 4#64 ∨ family place.mapping (rf .a0) = 6#64 := by
    rw [pointer]
    exact entry.familyValid
  have result := trace_entry place.mapping rf zero valid
  rw [pointer] at result
  obtain ⟨out, evaluation, reported⟩ := Option.map_eq_some_iff.mp result
  have answer : out.registers .a0 = reference (family place.mapping (endpoint s))
      (address place.mapping (endpoint s)) := (Prod.mk.inj reported).1
  have records : out.events = programEvents place s := (Prod.mk.inj reported).2
  have atStart : s.regs.get? .PC = some (sitePC (pc s) 0) := by
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.initialPC
  have grants : ∀ e ∈ out.events, ReadGranted (endpoint s) e.read := by
    rw [records]
    exact fun _ member => expected_granted entry member
  obtain ⟨t, available, script, returned, agreed, a0, kept, memory⟩ :=
    eval_replay_on entry.environment 33 0 rf s out 53 [.zero, .ra, .a0] evaluation
      (Stable.refl _ _ _ _) known (by simp) (by simp) (by simp) entry_defined_paths atStart linkEq grants
  have value : t.regs.get? .x10 = some (out.registers .a0) := agreed .a0 a0
  refine ⟨t, records ▸ script, returned, answer ▸ value, kept, memory, ?_⟩
  unfold programTrace
  rw [List.length_map, ← records]
  exact eval_size _ _ _ _ _ evaluation

theorem exact_completed {place : Placement} {s t : Machine} {events : List Observation}
    (entry : Entry place s) (c : Completed s t events) :
    VerifiedRun place s t ∧ events = programTrace place s := by
  obtain ⟨canonical, witness⟩ := run_verified entry
  obtain ⟨tEq, traceEq⟩ := c.1.unique witness.completed.1 c.2 witness.returned
  exact ⟨tEq.symm ▸ witness, traceEq⟩

theorem public_trace_exact {left right : Placement} {a b : Machine} (pin : PublicEq a b left right) :
    programTrace left a = programTrace right b := by
  unfold programTrace programEvents
  rw [pin.family, pin.address, pin.pc, pin.pointer]

end Discv5.IPLAN.RISCV64
