import Proofs.Discv5IPFitsRISCV64LANBoundary
import Proofs.Discv5IPFitsRISCV64Limits

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000

namespace Discv5.IPFits.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem slot_matches_fields {p : Placement} {initial : Machine} (i : Nat) (excluded plen : Address)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) =
      (((view p initial).byteAt (slotBase p initial i + 104#64) != 0#8) &&
       (slotBase p initial i != excluded) &&
       ((slot p initial i).endpoint.family == (candidate p initial).family) &&
       (Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat == 1#64) &&
       ((policy p initial).limitLAN || !(slot p initial i).endpoint.isLAN)) := by
  unfold slotMatches
  rw [hprefix]
  rfl


theorem prefix_result_cases (left right : Nat → BitVec 8) (bits : Nat) :
    Discv5.Reference.prefixEqual left right bits = 0#64 ∨ Discv5.Reference.prefixEqual left right bits = 1#64 := by
  unfold Discv5.Reference.prefixEqual
  split <;> simp

theorem lan_result_cases (family : Address) (address : Discv5.IPLAN.AddressBytes) :
    Discv5.IPLAN.reference family address = 0#64 ∨ Discv5.IPLAN.reference family address = 1#64 := by
  unfold Discv5.IPLAN.reference
  split <;> simp

theorem slot_hit_inactive {p : Placement} {initial : Machine} (i : Nat) (excluded : Address)
    (inactive : (view p initial).byteAt (slotBase p initial i + 104#64) = 0#8) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
  simp only [slotMatches, slot, inactive, show (0#8 != (0 : BitVec 8)) = false from rfl, Bool.false_and]

theorem slot_hit_excluded {p : Placement} {initial : Machine} (i : Nat) :
    slotMatches (policy p initial) (candidate p initial) (slotBase p initial i) (slot p initial i) = false := by
  simp only [slotMatches, slot, bne_self_eq_false, Bool.and_false, Bool.false_and]

theorem slot_hit_family_mismatch {p : Placement} {initial : Machine} (i : Nat) (excluded : Address)
    (different : (slot p initial i).endpoint.family ≠ (candidate p initial).family) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
  simp [slotMatches, different]

theorem slot_hit_prefix_mismatch {p : Placement} {initial : Machine} (i : Nat) (excluded plen : Address)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (different : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
  rw [slot_matches_fields i excluded plen hprefix]
  simp only [different, show (0#64 == 1#64) = false from rfl, Bool.and_false, Bool.false_and]

theorem slot_hit_family_bridge {p : Placement} {initial : Machine} (i : Nat) :
    (slot p initial i).endpoint.family = (candidate p initial).family ↔
      mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 = mappedBytes (view p initial) (candidateBase initial + 8#64) 8 := by
  change mappedBytes (view p initial) (slotBase p initial i + 72#64 + 8#64) 8 = _ ↔ _
  rw [show slotBase p initial i + 72#64 + 8#64 = slotBase p initial i + 80#64 by simp [BitVec.add_assoc]]
  rfl


theorem slot_hit_match {p : Placement} {initial : Machine} (i : Nat) (excluded plen : Address)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : (slot p initial i).endpoint.family = (candidate p initial).family)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (lanOK : (policy p initial).limitLAN = true ∨ (slot p initial i).endpoint.isLAN = false) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = true := by
  have prefixOne : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 1#64 := by
    rcases prefix_result_cases (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat with h | h
    · exact False.elim (same h)
    · exact h
  have ha : ((view p initial).byteAt (slotBase p initial i + 104#64) != 0#8) = true := by simpa using active
  have hp : (slotBase p initial i != excluded) = true := by simpa using different
  rw [slot_matches_fields i excluded plen hprefix, ha, hp, familySame, prefixOne]
  rcases lanOK with limit | nonlan
  · simp only [beq_self_eq_true, Bool.true_and, limit, Bool.true_or]
  · simp only [beq_self_eq_true, Bool.true_and, nonlan, Bool.not_false, Bool.or_true]

theorem slot_hit_LAN {p : Placement} {initial : Machine} (i : Nat) (excluded plen : Address)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (disabled : (policy p initial).limitLAN = false)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
  have one : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 1#64 := by
    rcases lan_result_cases (slot p initial i).endpoint.family (slot p initial i).endpoint.address with h | h
    · exact False.elim (isLAN h)
    · exact h
  have endpointLAN : (slot p initial i).endpoint.isLAN = true := by
    unfold Endpoint.isLAN
    rw [one]
    rfl
  rw [slot_matches_fields i excluded plen hprefix]
  simp only [disabled, Bool.false_or, endpointLAN, Bool.not_true, Bool.and_false]

theorem slot_lan_flag {p : Placement} {initial : Machine} :
    (policy p initial).limitLAN = (mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 != 0#64) := by
  change (mappedBytes (view p initial) (stateBase p initial + 0x828#64) 8 != 0#64) = _
  rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]


def LoopKept (s t : Machine) : Prop :=
  ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false →
    r ≠ .x1 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r

def RoundResult (p : Placement) (initial s : Machine) (base : Address) (i : Nat)
    (excluded bucket count total bucketCount : Address) (t : Machine) : Prop :=
  Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
  t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
  t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
  t.regs.get? .x22 = some (if slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) then total + 1#64 else total) ∧
  t.regs.get? .x23 = some (if slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) then
    bucketCount + if (slot p initial i).bucket.zeroExtend 64 = bucket then 1#64 else 0#64 else bucketCount) ∧
  LoopKept s t

theorem round_skip {p : Placement} {initial s t : Machine} {base : Address} {i : Nat}
    {excluded bucket count total bucketCount : Address}
    (miss : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false)
    (cursor : Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t)
    (pointer : t.regs.get? .x20 = some (slotBase p initial i + 448#64))
    (countReg : t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64))
    (totalReg : t.regs.get? .x22 = some total) (bucketReg : t.regs.get? .x23 = some bucketCount)
    (kept : LoopKept s t) : RoundResult p initial s base i excluded bucket count total bucketCount t := by
  exact ⟨cursor, pointer, countReg, by simpa only [miss, Bool.false_eq_true, if_false] using totalReg,
    by simpa only [miss, Bool.false_eq_true, if_false] using bucketReg, kept⟩

theorem round_hit {p : Placement} {initial s t : Machine} {base : Address} {i : Nat}
    {excluded bucket count total bucketCount : Address}
    (hit : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = true)
    (cursor : Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t)
    (pointer : t.regs.get? .x20 = some (slotBase p initial i + 448#64))
    (countReg : t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64))
    (totalReg : t.regs.get? .x22 = some (total + 1#64))
    (bucketReg : t.regs.get? .x23 = some (bucketCount + if ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64 = bucket then 1#64 else 0#64))
    (kept : LoopKept s t) : RoundResult p initial s base i excluded bucket count total bucketCount t := by
  refine ⟨cursor, pointer, countReg, by simpa only [hit, if_true] using totalReg, ?_, kept⟩
  rw [hit]
  exact bucketReg


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem scan_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded bucket count total bucketCount : Address)
    (bits : plen.toNat ≤ 128) (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some count) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ RoundResult p initial s base i excluded bucket count total bucketCount t := by
  by_cases active : (view p initial).byteAt (slotBase p initial i + 104#64) = 0#8
  · obtain ⟨t, trace, run, atNext, hp, hc, kept⟩ := inactive_slot_round entry cursor i within count slotReg countReg active
    have miss := slot_hit_inactive i excluded active
    refine ⟨t, _, run.toReplay, round_skip miss atNext hp hc ?_ ?_ ?_⟩
    · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
    · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
    · intro r wp wl h1 h17 h20 h21 h22 h23
      have hpc : r ≠ .PC := by intro eq; subst r; cases wp
      have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
      have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
      exact kept r hpc hn h5 h20 h21
  · by_cases excludedEq : slotBase p initial i = excluded
    · have hex : s.regs.get? .x19 = some (slotBase p initial i) := by simpa [excludedEq] using excludedReg
      obtain ⟨t, trace, run, atNext, hp, hc, kept⟩ := excluded_slot_round entry cursor i within count slotReg hex countReg active
      have miss : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
        rw [← excludedEq]
        exact slot_hit_excluded i
      refine ⟨t, _, run.toReplay, round_skip miss atNext hp hc ?_ ?_ ?_⟩
      · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
      · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
      · intro r wp wl h1 h17 h20 h21 h22 h23
        have hpc : r ≠ .PC := by intro eq; subst r; cases wp
        have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
        have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
        exact kept r hpc hn h5 h20 h21
    · by_cases familyEq : (slot p initial i).endpoint.family = (candidate p initial).family
      · have familySame := (slot_hit_family_bridge i).mp familyEq
        by_cases prefixEq : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64
        · obtain ⟨t, trace, run, atNext, hp, hc, kept⟩ := active_prefix_mismatch_round entry cursor i within plen count excluded bits slotReg excludedReg candidateReg prefixReg countReg active excludedEq familySame prefixEq
          have miss := slot_hit_prefix_mismatch i excluded plen hprefix prefixEq
          refine ⟨t, trace, run, round_skip miss atNext hp hc ?_ ?_ ?_⟩
          · exact (kept .x22 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
          · exact (kept .x23 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
          · intro r wp wl h1 h17 h20 h21 h22 h23
            have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact kept r wp h1 h5 h6 h20 h21
        · by_cases policyZero : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
          · by_cases lanZero : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64
            · have nonlan : (slot p initial i).endpoint.isLAN = false := by
                unfold Endpoint.isLAN
                rw [lanZero]
                rfl
              have hit := slot_hit_match i excluded plen hprefix active excludedEq familyEq prefixEq (.inr nonlan)
              obtain ⟨t, trace, run, atNext, hp, hc, ht, hb, kept⟩ := active_prefix_nonLAN_round entry cursor i within plen excluded total bucketCount bucket count bits slotReg excludedReg candidateReg prefixReg state totalReg bucketReg wanted countReg active excludedEq familySame prefixEq policyZero lanZero
              exact ⟨t, trace, run, round_hit hit atNext hp hc ht hb kept⟩
            · have disabled : (policy p initial).limitLAN = false := by
                rw [slot_lan_flag, policyZero]
                rfl
              have miss := slot_hit_LAN i excluded plen hprefix disabled lanZero
              obtain ⟨t, trace, run, atNext, hp, hc, kept⟩ := active_prefix_LAN_round entry cursor i within plen excluded count bits slotReg excludedReg candidateReg prefixReg state countReg active excludedEq familySame prefixEq policyZero lanZero
              refine ⟨t, trace, run, round_skip miss atNext hp hc ?_ ?_ ?_⟩
              · exact (kept .x22 rfl rfl (by decide) (by decide) (by decide) (by decide)).trans totalReg
              · exact (kept .x23 rfl rfl (by decide) (by decide) (by decide) (by decide)).trans bucketReg
              · intro r wp wl h1 h17 h20 h21 h22 h23
                exact kept r wp wl h1 h17 h20 h21
          · have enabled : (policy p initial).limitLAN = true := by
              rw [slot_lan_flag]
              simpa using policyZero
            have hit := slot_hit_match i excluded plen hprefix active excludedEq familyEq prefixEq (.inl enabled)
            obtain ⟨t, trace, run, atNext, hp, hc, ht, hb, kept⟩ := active_prefix_match_enabled_round entry cursor i within plen total bucketCount bucket count excluded bits slotReg excludedReg candidateReg prefixReg countReg state totalReg bucketReg wanted active excludedEq familySame prefixEq policyZero
            refine ⟨t, trace, run, round_hit hit atNext hp hc ht hb ?_⟩
            intro r wp wl h1 h17 h20 h21 h22 h23
            have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact kept r wp h1 h5 h6 h17 h20 h21 h22 h23
      · have familyDifferent : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 ≠ mappedBytes (view p initial) (candidateBase initial + 8#64) 8 := fun h => familyEq ((slot_hit_family_bridge i).mpr h)
        obtain ⟨t, trace, run, atNext, hp, hc, kept⟩ := active_family_mismatch_round entry cursor i within count excluded slotReg excludedReg candidateReg countReg active excludedEq familyDifferent
        have miss := slot_hit_family_mismatch i excluded familyEq
        refine ⟨t, _, run.toReplay, round_skip miss atNext hp hc ?_ ?_ ?_⟩
        · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
        · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
        · intro r wp wl h1 h17 h20 h21 h22 h23
          have hpc : r ≠ .PC := by intro eq; subst r; cases wp
          have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
          have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
          have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
          exact kept r hpc hn h5 h6 h20 h21


def scanWordStep (p : Placement) (initial : Machine) (excluded bucket : Address) (i : Nat)
    (total bucketCount : Address) : Address × Address :=
  if slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) then
    (total + 1#64, bucketCount + if (slot p initial i).bucket.zeroExtend 64 = bucket then 1#64 else 0#64)
  else (total, bucketCount)

def scanWords (p : Placement) (initial : Machine) (excluded bucket : Address) : Nat → Nat → Address → Address → Address × Address
  | _, 0, total, bucketCount => (total, bucketCount)
  | i, n + 1, total, bucketCount =>
    let next := scanWordStep p initial excluded bucket i total bucketCount
    scanWords p initial excluded bucket (i + 1) n next.1 next.2

theorem scan_count_decrement (n : Nat) :
    BitVec.ofNat 64 (n + 1) + (-1 : BitVec 12).signExtend 64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  change BitVec.ofNat 64 n + 1#64 + (-1#64) = BitVec.ofNat 64 n
  rw [BitVec.add_assoc]
  simp

theorem scan_pointer_next (p : Placement) (initial : Machine) (i : Nat) :
    slotBase p initial i + 448#64 = slotBase p initial (i + 1) := by
  unfold slotBase stride
  rw [BitVec.add_assoc, show 448#64 = BitVec.ofNat 64 448 from rfl, ← BitVec.ofNat_add]
  congr 1
  congr 1
  omega

theorem LoopKept.trans {s t u : Machine} (first : LoopKept s t) (second : LoopKept t u) : LoopKept s u := by
  intro r wp wl h1 h17 h20 h21 h22 h23
  exact (second r wp wl h1 h17 h20 h21 h22 h23).trans (first r wp wl h1 h17 h20 h21 h22 h23)

set_option maxHeartbeats 1800000 in
theorem scan_loop {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (i n : Nat) (positive : 0 < n) (bound : i + n ≤ slots)
    (plen excluded bucket total bucketCount : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some (BitVec.ofNat 64 n)) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Cursor p initial base 80 t ∧
      t.regs.get? .x22 = some (scanWords p initial excluded bucket i n total bucketCount).1 ∧
      t.regs.get? .x23 = some (scanWords p initial excluded bucket i n total bucketCount).2 ∧ LoopKept s t := by
  induction n generalizing i s total bucketCount with
  | zero => omega
  | succ n ih =>
    have within : i < slots := by omega
    obtain ⟨u, trace, run, atNext, hp, hc, ht, hb, kept⟩ :=
      scan_round entry cursor i within plen excluded bucket (BitVec.ofNat 64 (n + 1)) total bucketCount bits hprefix
        slotReg excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
    rw [scan_count_decrement] at atNext hc
    rw [scan_pointer_next] at hp
    let next := scanWordStep p initial excluded bucket i total bucketCount
    have ht' : u.regs.get? .x22 = some next.1 := by
      cases h : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using ht
    have hb' : u.regs.get? .x23 = some next.2 := by
      cases h : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using hb
    by_cases final : n = 0
    · subst n
      change Cursor p initial base 80 u at atNext
      refine ⟨u, trace, run, atNext, ?_, ?_, kept⟩
      · simpa only [scanWords, next] using ht'
      · simpa only [scanWords, next] using hb'
    · have npos : 0 < n := by omega
      have small : n < 2^64 := by unfold slots at bound; omega
      have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro eq
        have nat := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nat
        omega
      rw [if_neg nz] at atNext
      have ex := (kept .x19 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
      have ca := (kept .x9 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
      have pr := (kept .x24 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans prefixReg
      have st := (kept .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
      have bu := (kept .x18 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
      obtain ⟨t, tail, run', endCursor, endTotal, endBucket, endKept⟩ := ih (i + 1) (by omega) (by omega)
        next.1 next.2 atNext hp ex ca pr st bu hc ht' hb'
      refine ⟨t, trace ++ tail, run.append run', endCursor, ?_, ?_, kept.trans endKept⟩
      · simpa only [scanWords, next] using endTotal
      · simpa only [scanWords, next] using endBucket


def scanNats (p : Placement) (initial : Machine) (excluded bucket : Address) : Nat → Nat → Counts → Counts
  | _, 0, counts => counts
  | i, n + 1, counts =>
    scanNats p initial excluded bucket (i + 1) n (countSlot (policy p initial) (candidate p initial) bucket excluded counts (slot p initial i))

theorem scan_word_step_reference (p : Placement) (initial : Machine) (excluded bucket : Address)
    (i : Nat) (counts : Counts) :
    scanWordStep p initial excluded bucket i (BitVec.ofNat 64 counts.1) (BitVec.ofNat 64 counts.2) =
      (BitVec.ofNat 64 (countSlot (policy p initial) (candidate p initial) bucket excluded counts (slot p initial i)).1,
       BitVec.ofNat 64 (countSlot (policy p initial) (candidate p initial) bucket excluded counts (slot p initial i)).2) := by
  unfold scanWordStep countSlot
  cases hit : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) with
  | false => simp only [hit, Bool.false_eq_true, if_false]
  | true =>
    by_cases same : (slot p initial i).bucket.zeroExtend 64 = bucket
    · have h : ((slot p initial i).bucket.zeroExtend 64 == bucket) = true := by simpa using same
      simp only [hit, if_true, h, same, beq_self_eq_true, BitVec.ofNat_add]
    · have h : ((slot p initial i).bucket.zeroExtend 64 == bucket) = false := by simpa using same
      simp only [hit, if_true, h, Bool.false_eq_true, if_false, same, BitVec.ofNat_add]

theorem scan_words_reference (p : Placement) (initial : Machine) (excluded bucket : Address)
    (i n : Nat) (counts : Counts) :
    scanWords p initial excluded bucket i n (BitVec.ofNat 64 counts.1) (BitVec.ofNat 64 counts.2) =
      (BitVec.ofNat 64 (scanNats p initial excluded bucket i n counts).1,
       BitVec.ofNat 64 (scanNats p initial excluded bucket i n counts).2) := by
  induction n generalizing i counts with
  | zero => rfl
  | succ n ih =>
    simp only [scanWords, scanNats, scan_word_step_reference]
    exact ih (i + 1) _

theorem scan_nats_fold (p : Placement) (initial : Machine) (excluded bucket : Address)
    (i n : Nat) (counts : Counts) :
    scanNats p initial excluded bucket i n counts =
      (List.ofFn (fun j : Fin n => slot p initial (i + j.val))).foldl
        (countSlot (policy p initial) (candidate p initial) bucket excluded) counts := by
  induction n generalizing i counts with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons]
    change scanNats p initial excluded bucket (i + 1) n
      (countSlot (policy p initial) (candidate p initial) bucket excluded counts (slot p initial i)) = _
    rw [ih]
    congr 1
    congr 1
    funext j
    congr 1
    simp only [Fin.val_succ]
    omega


def referenceCounts (p : Placement) (initial : Machine) (excluded bucket : Address) : Counts :=
  (List.ofFn (fun j : Fin slots => slot p initial j.val)).foldl
    (countSlot (policy p initial) (candidate p initial) bucket excluded) (0, 0)

theorem scan_words_reference_counts (p : Placement) (initial : Machine) (excluded bucket : Address) :
    scanWords p initial excluded bucket 0 slots 0#64 0#64 =
      (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).1,
       BitVec.ofNat 64 (referenceCounts p initial excluded bucket).2) := by
  have words := scan_words_reference p initial excluded bucket 0 slots (0, 0)
  have folded := scan_nats_fold p initial excluded bucket 0 slots (0, 0)
  simp only [Nat.zero_add] at folded
  change scanNats p initial excluded bucket 0 slots (0, 0) = referenceCounts p initial excluded bucket at folded
  rw [folded] at words
  exact words

theorem scan_reference_loop {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (tableBase p initial)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some 442#64) (totalReg : s.regs.get? .x22 = some 0#64)
    (bucketReg : s.regs.get? .x23 = some 0#64) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Cursor p initial base 80 t ∧
      t.regs.get? .x22 = some (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).1) ∧
      t.regs.get? .x23 = some (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).2) ∧ LoopKept s t := by
  have ptr : s.regs.get? .x20 = some (slotBase p initial 0) := by simpa [slotBase] using slotReg
  obtain ⟨t, trace, run, atEnd, ht, hb, kept⟩ := scan_loop entry 0 slots (by decide) (by decide)
    plen excluded bucket 0#64 0#64 bits hprefix cursor ptr excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
  rw [scan_words_reference_counts] at ht hb
  exact ⟨t, trace, run, atEnd, ht, hb, kept⟩


theorem reference_counts_bounds (p : Placement) (initial : Machine) (excluded bucket : Address) :
    (referenceCounts p initial excluded bucket).1 ≤ slots ∧
      (referenceCounts p initial excluded bucket).2 ≤ (referenceCounts p initial excluded bucket).1 := by
  have bounds := Discv5.IPFits.foldl_bounds (policy p initial) (candidate p initial) bucket excluded
    (List.ofFn (fun j : Fin slots => slot p initial j.val)) (0, 0) (by decide)
  simpa only [referenceCounts, List.length_ofFn, Nat.zero_add] using bounds

theorem reference_count_toNat (p : Placement) (initial : Machine) (excluded bucket : Address) :
    (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).1).toNat = (referenceCounts p initial excluded bucket).1 ∧
    (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).2).toNat = (referenceCounts p initial excluded bucket).2 := by
  have h := reference_counts_bounds p initial excluded bucket
  have small1 : (referenceCounts p initial excluded bucket).1 < 2^64 := by unfold slots at h; omega
  have small2 : (referenceCounts p initial excluded bucket).2 < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small1, Nat.mod_eq_of_lt small2, and_self]

end Discv5.IPFits.RISCV64
