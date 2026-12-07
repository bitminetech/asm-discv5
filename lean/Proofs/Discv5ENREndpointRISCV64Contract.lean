import Proofs.Discv5ENREndpointRISCV64Replay
import Proofs.Discv5ENREndpointRISCV64Paths
import Requirements.Discv5ENREndpointRISCV64

namespace Discv5.ENREndpoint.RISCV64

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

private theorem alignedOffset (base : Address) (off w : Nat)
    (baseAlign : base.toNat % 8 = 0) (size : w = 4 ∨ w = 8) (aligned : off % w = 0) :
    (base + BitVec.ofNat 64 off).toNat % w = 0 := by
  have widthDvd : w ∣ 2^64 := by rcases size with rfl | rfl <;> decide
  have dividesWord : w ∣ 8 := by rcases size with rfl | rfl <;> decide
  have baseAligned : base.toNat % w = 0 := by
    rw [← Nat.mod_mod_of_dvd _ dividesWord, baseAlign, Nat.zero_mod]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ widthDvd, Nat.add_mod,
    baseAligned, Nat.mod_mod_of_dvd _ widthDvd, aligned]
  exact Nat.zero_mod _

private theorem readAllowed {place : Placement} {s : Machine} (entry : Entry place s) (off w : Nat)
    (near : 80 ≤ off) (fits : off + w ≤ 128) (size : w = 4 ∨ w = 8) (aligned : off % w = 0) :
    ReadGranted (source s) (some (source s + BitVec.ofNat 64 off, w)) := by
  have bounded : (source s).toNat + 128 ≤ 2^64 := entry.inputExtent
  have inputValid : (input (source s)).Valid := by
    change (source s + 80#64).toNat + 48 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((source s).toNat + 80) % 2^64 + 48 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨size, alignedOffset _ _ _ entry.inputAlignment size aligned, ?_⟩
  have position : source s + BitVec.ofNat 64 off =
      (input (source s)).base + BitVec.ofNat 64 (off - 80) := by
    change source s + BitVec.ofNat 64 off = source s + 80#64 + BitVec.ofNat 64 (off - 80)
    rw [BitVec.add_assoc, show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add]
    have same : 80 + (off - 80) = off := by omega
    rw [same]
  rw [position]
  exact region_span inputValid (by change off - 80 + w ≤ 48; omega)

theorem writeAllowed {place : Placement} {s : Machine} (entry : Entry place s) (off w : Nat)
    (fits : off + w ≤ 32) (size : w = 4 ∨ w = 8) (aligned : off % w = 0) (data : BitVec (8 * w)) :
    WriteGranted (destination s) (some ⟨destination s + BitVec.ofNat 64 off, w, data⟩) :=
  ⟨size, alignedOffset _ _ _ entry.outputAlignment size aligned, region_span entry.outputExtent fits⟩

theorem site_read_granted {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) :
    ReadGranted (source s) (readAt (source s) i) := by
  unfold readAt
  split
  · exact readAllowed entry 120 8 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 88 8 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 88 8 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 80 4 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 112 8 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 96 8 (by decide) (by decide) (by decide) (by decide)
  · exact readAllowed entry 104 8 (by decide) (by decide) (by decide) (by decide)
  · exact True.intro

theorem site_store_granted {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) (r : RecordFields) :
    WriteGranted (destination s) (storeAt (destination s) r i) := by
  have origin (v : BitVec 64) : WriteGranted (destination s) (some ⟨destination s, 8, v⟩) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      writeAllowed entry 0 8 (by decide) (by decide) (by decide) v
  unfold storeAt
  split
  · exact origin 0
  · exact writeAllowed entry 8 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 16 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 24 8 (by decide) (by decide) (by decide) _
  · exact origin _
  · exact writeAllowed entry 8 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 16 4 (by decide) (by decide) (by decide) _
  · exact origin _
  · exact writeAllowed entry 8 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 16 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 24 8 (by decide) (by decide) (by decide) _
  · exact True.intro

theorem Entry.environment {place : Placement} {s : Machine} (entry : Entry place s) :
    Environment place (pc s) (source s) (destination s) (link s) s :=
  ⟨entry.boundary, entry.image, entry.width, entry.alignment, entry.returnAligned, entry.returnOutside⟩

def programEvents (place : Placement) (s : Machine) : List Footprint :=
  let f := fields place.mapping (source s)
  footprints (source s) (destination s) f (route f)

def programTrace (place : Placement) (s : Machine) : List Observation :=
  (programEvents place s).map (observationAt (pc s))

theorem expected_granted {place : Placement} {s : Machine} (entry : Entry place s) {e : Footprint}
    (member : e ∈ programEvents place s) :
    ReadGranted (source s) e.read ∧ WriteGranted (destination s) e.write := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact ⟨site_read_granted entry i, site_store_granted entry i _⟩

theorem observations_granted {place : Placement} {s : Machine} (entry : Entry place s)
    {e : Observation} (member : e ∈ programTrace place s) : Granted place s e := by
  obtain ⟨f, listed, rfl⟩ := List.mem_map.mp member
  have grant := expected_granted entry listed
  refine ⟨?_, ?_, ?_⟩
  · intro group fetch i inside
    have span := covered_granules entry.width entry.alignment (site_geometry f.slot) fetch
    exact ⟨span i inside, entry.boundary.executeGrant _ (span i inside)⟩
  · intro a width actual
    have h : f.read = some (a, width) := actual
    have reads := grant.1
    rw [h] at reads
    exact ⟨reads.1, reads.2.1, fun i inside =>
      ⟨reads.2.2 i inside, entry.boundary.readGrant _ (reads.2.2 i inside)⟩⟩
  · intro a width actual
    obtain ⟨w, h, eq⟩ := Option.map_eq_some_iff.mp actual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have writes := grant.2
    rw [h] at writes
    exact ⟨writes.1, writes.2.1, fun i inside =>
      ⟨writes.2.2 i inside, entry.boundary.writeGrant _ (writes.2.2 i inside)⟩⟩

theorem route_bound (r : RecordFields) : (route r).length ≤ 32 := by
  cases f4 : route4 r <;> cases f6 : route6 r <;>
    cases specific : r.presence[3] <;> cases inherit : r.presence[1] <;>
    by_cases v4 : r.port4 = 0#64 <;> by_cases v6 : r.port6 = 0#64 <;>
    simp [route, tail6, portTail, f4, f6, specific, inherit, v4, v6]

structure VerifiedRun (place : Placement) (s t : Machine) : Prop where
  script : Script place (pc s) (source s) (destination s) (link s) s s (programEvents place s) t
  returned : t.regs.get? .PC = some (link s)
  value : t.regs.get? .x10 = some (reference (fields place.mapping (source s))).1
  kept : Kept s t
  memory : t.mem = (writeEvents place s (programEvents place s)).mem
  bounded : (programTrace place s).length ≤ 32

theorem VerifiedRun.completed {place : Placement} {s t : Machine} (result : VerifiedRun place s t) :
    Completed s t (programTrace place s) := ⟨result.script.replay, result.returned⟩

theorem run_verified {place : Placement} {s : Machine} (entry : Entry place s) :
    ∃ t, VerifiedRun place s t := by
  obtain ⟨rf, known⟩ := entry.fullRegs
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  have pointer : rf .a0 = source s := by
    have r : s.regs.get? .x10 = some (rf .a0) := known .a0
    simp [source, r]
  have target : rf .a1 = destination s := by
    have r : s.regs.get? .x11 = some (rf .a1) := known .a1
    simp [destination, r]
  have linkEq : rf .ra = link s := by
    have r : s.regs.get? .x1 = some (rf .ra) := known .ra
    simp [link, r]
  have result := eval_expected place.mapping rf zero
  have rewritten : (eval place.mapping 32 0 rf).map summary =
      some ((reference (fields place.mapping (source s))).1, programEvents place s) := by
    rw [result]
    unfold programEvents
    rw [pointer, target]
  obtain ⟨out, evaluation, reported⟩ := Option.map_eq_some_iff.mp rewritten
  have answer : out.registers .a0 = (reference (fields place.mapping (source s))).1 := (Prod.mk.inj reported).1
  have records : out.events = programEvents place s := (Prod.mk.inj reported).2
  have atStart : s.regs.get? .PC = some (sitePC (pc s) 0) := by
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.initialPC
  have grants : ∀ e ∈ out.events, ReadGranted (source s) e.read ∧ WriteGranted (destination s) e.write := by
    rw [records]
    exact fun _ listed => expected_granted entry listed
  obtain ⟨t, script, returned, agreed, kept, memory⟩ :=
    eval_replay entry.environment 32 0 rf s out evaluation (Stable.refl _ _ _ _) known atStart linkEq grants
  have value : t.regs.get? .x10 = some (out.registers .a0) := agreed .a0
  refine ⟨t, records ▸ script, returned, answer ▸ value, kept, records ▸ memory, ?_⟩
  simp only [programTrace, programEvents, footprints, List.length_map]
  exact route_bound _

theorem exact_completed {place : Placement} {s t : Machine} {events : List Observation}
    (entry : Entry place s) (c : Completed s t events) :
    VerifiedRun place s t ∧ events = programTrace place s := by
  obtain ⟨canonical, witness⟩ := run_verified entry
  obtain ⟨tEq, traceEq⟩ := c.1.unique witness.completed.1 c.2 witness.returned
  exact ⟨tEq.symm ▸ witness, traceEq⟩

end Discv5.ENREndpoint.RISCV64
