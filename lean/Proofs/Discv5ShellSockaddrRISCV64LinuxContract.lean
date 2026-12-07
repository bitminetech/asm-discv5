import Proofs.Discv5ShellSockaddrRISCV64LinuxReplay
import Proofs.Discv5ShellSockaddrRISCV64LinuxPaths
import Requirements.Discv5ShellSockaddrRISCV64Linux

namespace Discv5.ShellSockaddr.RISCV64.Linux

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
    (baseAlign : base.toNat % 8 = 0) (size : w = 2 ∨ w = 4 ∨ w = 8) (aligned : off % w = 0) :
    (base + BitVec.ofNat 64 off).toNat % w = 0 := by
  have widthDvd : w ∣ 2^64 := by rcases size with rfl | rfl | rfl <;> decide
  have dividesWord : w ∣ 8 := by rcases size with rfl | rfl | rfl <;> decide
  have baseAligned : base.toNat % w = 0 := by
    rw [← Nat.mod_mod_of_dvd _ dividesWord, baseAlign, Nat.zero_mod]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ widthDvd, Nat.add_mod,
    baseAligned, Nat.mod_mod_of_dvd _ widthDvd, aligned]
  exact Nat.zero_mod _

private theorem readAllowed {place : Placement} {s : Machine} (entry : Entry place s) (off w : Nat)
    (fits : off + w ≤ 32) (size : w = 4 ∨ w = 8) (aligned : off % w = 0) :
    ReadGranted (source s) (some (source s + BitVec.ofNat 64 off, w)) :=
  ⟨size, alignedOffset _ _ _ entry.inputAlignment (.inr size) aligned, region_span entry.inputExtent fits⟩

theorem writeAllowed {place : Placement} {s : Machine} (entry : Entry place s) (off w : Nat)
    (fits : off + w ≤ 32) (size : w = 2 ∨ w = 4 ∨ w = 8) (aligned : off % w = 0) (data : BitVec (8 * w)) :
    WriteGranted (destination s) (some ⟨destination s + BitVec.ofNat 64 off, w, data⟩) :=
  ⟨size, alignedOffset _ _ _ entry.outputAlignment size aligned, region_span entry.outputExtent fits⟩

theorem site_read_granted {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) :
    ReadGranted (source s) (readAt (source s) i) := by
  have origin : ReadGranted (source s) (some (source s, 8)) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      readAllowed entry 0 8 (by decide) (by decide) (by decide)
  unfold readAt
  split
  · exact readAllowed entry 8 8 (by decide) (by decide) (by decide)
  · exact origin
  · exact readAllowed entry 16 4 (by decide) (by decide) (by decide)
  · exact readAllowed entry 16 4 (by decide) (by decide) (by decide)
  · exact readAllowed entry 16 8 (by decide) (by decide) (by decide)
  · exact readAllowed entry 24 8 (by decide) (by decide) (by decide)
  · exact True.intro

theorem site_store_granted {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) (r : Fields) :
    WriteGranted (destination s) (storeAt (destination s) r i) := by
  have origin (w : Nat) (v : BitVec (8 * w)) (size : w = 2 ∨ w = 4 ∨ w = 8) :
      WriteGranted (destination s) (some ⟨destination s, w, v⟩) := by
    rcases size with rfl | rfl | rfl <;>
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        writeAllowed entry 0 _ (by decide) (by decide) (by decide) v
  unfold storeAt
  split
  · exact origin 8 0 (by decide)
  · exact writeAllowed entry 8 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 16 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 24 8 (by decide) (by decide) (by decide) _
  · exact origin 2 2 (by decide)
  · exact writeAllowed entry 2 2 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 2 2 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 4 4 (by decide) (by decide) (by decide) _
  · exact origin 2 10 (by decide)
  · exact writeAllowed entry 8 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 16 8 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 18 2 (by decide) (by decide) (by decide) _
  · exact writeAllowed entry 20 4 (by decide) (by decide) (by decide) _
  · exact True.intro

theorem Entry.environment {place : Placement} {s : Machine} (entry : Entry place s) :
    Environment place (pc s) (source s) (destination s) (link s) s :=
  ⟨entry.boundary, entry.image, entry.width, entry.alignment, entry.returnAligned, entry.returnOutside⟩

def programEvents (place : Placement) (s : Machine) : List Footprint :=
  let f := fields place.mapping (source s)
  footprints (source s) (destination s) f (route (socketFamily s) f.family)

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

theorem route_bound (family tag : Address) : (route family tag).length ≤ 33 := by
  by_cases f4 : family = 4#64 <;> by_cases f6 : family = 6#64 <;>
    by_cases t4 : tag = 4#64 <;> by_cases t6 : tag = 6#64 <;> simp [route, bad, f4, f6, t4, t6]

structure VerifiedRun (place : Placement) (s t : Machine) : Prop where
  script : Script place (pc s) (source s) (destination s) (link s) s s (programEvents place s) t
  returned : t.regs.get? .PC = some (link s)
  value : t.regs.get? .x10 = some (resultLength (socketFamily s) (fields place.mapping (source s)).family)
  kept : Kept s t
  memory : t.mem = (writeEvents place s (programEvents place s)).mem
  bounded : (programTrace place s).length ≤ 33

theorem VerifiedRun.completed {place : Placement} {s t : Machine} (result : VerifiedRun place s t) :
    Completed s t (programTrace place s) := ⟨result.script.replay, result.returned⟩

theorem run_verified {place : Placement} {s : Machine} (entry : Entry place s) :
    ∃ t, VerifiedRun place s t := by
  obtain ⟨rf, known⟩ := entry.fullRegs
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  have pointer : rf .a0 = source s := by
    have r : s.regs.get? .x10 = some (rf .a0) := known .a0
    simp [source, r]
  have target : rf .a2 = destination s := by
    have r : s.regs.get? .x12 = some (rf .a2) := known .a2
    simp [destination, r]
  have family : rf .a1 = socketFamily s := by
    have r : s.regs.get? .x11 = some (rf .a1) := known .a1
    simp [socketFamily, r]
  have linkEq : rf .ra = link s := by
    have r : s.regs.get? .x1 = some (rf .ra) := known .ra
    simp [link, r]
  have result := eval_expected place.mapping rf zero
  have rewritten : (eval place.mapping 33 0 rf).map summary =
      some ((resultLength (socketFamily s) (fields place.mapping (source s)).family), programEvents place s) := by
    rw [result]
    unfold programEvents
    rw [pointer, target, family]
  obtain ⟨out, evaluation, reported⟩ := Option.map_eq_some_iff.mp rewritten
  have answer : out.registers .a0 = (resultLength (socketFamily s) (fields place.mapping (source s)).family) := (Prod.mk.inj reported).1
  have records : out.events = programEvents place s := (Prod.mk.inj reported).2
  have atStart : s.regs.get? .PC = some (sitePC (pc s) 0) := by
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.initialPC
  have grants : ∀ e ∈ out.events, ReadGranted (source s) e.read ∧ WriteGranted (destination s) e.write := by
    rw [records]
    exact fun _ listed => expected_granted entry listed
  obtain ⟨t, script, returned, agreed, kept, memory⟩ :=
    eval_replay entry.environment 33 0 rf s out evaluation (Stable.refl _ _ _ _) known atStart linkEq grants
  have value : t.regs.get? .x10 = some (out.registers .a0) := agreed .a0
  refine ⟨t, records ▸ script, returned, answer ▸ value, kept, records ▸ memory, ?_⟩
  simp only [programTrace, programEvents, footprints, List.length_map]
  exact route_bound _ _

theorem exact_completed {place : Placement} {s t : Machine} {events : List Observation}
    (entry : Entry place s) (c : Completed s t events) :
    VerifiedRun place s t ∧ events = programTrace place s := by
  obtain ⟨canonical, witness⟩ := run_verified entry
  obtain ⟨tEq, traceEq⟩ := c.1.unique witness.completed.1 c.2 witness.returned
  exact ⟨tEq.symm ▸ witness, traceEq⟩

end Discv5.ShellSockaddr.RISCV64.Linux
