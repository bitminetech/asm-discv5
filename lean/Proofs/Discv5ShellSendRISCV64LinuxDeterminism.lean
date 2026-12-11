import Proofs.Discv5ShellSendRISCV64LinuxComplete

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

local notation "ChildSite" => Discv5.LoadBE.RISCV64.Site

private theorem ordered_offsets : (sites.map Site.offset).Pairwise (· < ·) := by decide +kernel

theorem siteFor {s : Site} (h : s ∈ sites) : ∃ i : Slot, siteAt i = s := by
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

private theorem offsetSmall {site : Site} (member : site ∈ sites) : site.offset < 132 := by
  have checked : ∀ i : Slot, (siteAt i).offset < 132 := by decide +kernel
  obtain ⟨i, rfl⟩ := siteFor member
  exact checked i

private theorem uniqueParentSite {base : Address} {a b : Site}
    (ha : a ∈ sites) (hb : b ∈ sites)
    (equal : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.offset < 2^64 by have := offsetSmall ha; omega),
    Nat.mod_eq_of_lt (show b.offset < 2^64 by have := offsetSmall hb; omega)] at n
  obtain ⟨i, rfl⟩ := siteFor ha
  obtain ⟨j, rfl⟩ := siteFor hb
  exact congrArg siteAt (slot_eq n)

private theorem childOffsetSmall {site : ChildSite}
    (member : site ∈ Discv5.ShellSockaddr.RISCV64.Linux.sites) : site.offset < 144 := by
  obtain ⟨slot, eq⟩ := Discv5.ShellSockaddr.RISCV64.Linux.site_for member
  rw [← eq]
  have bound : ∀ slot : Discv5.ShellSockaddr.RISCV64.Linux.Slot,
      (Discv5.ShellSockaddr.RISCV64.Linux.siteAt slot).offset < 144 := by decide +kernel
  exact bound slot

private theorem parentChildAddressApart {base : Address} {parent child : Nat}
    (hp : parent < 132) (hc : child < 144) :
    base + BitVec.ofNat 64 parent ≠ childBase base + BitVec.ofNat 64 child := by
  intro equal
  rw [childBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_inj] at equal
  have n := congrArg BitVec.toNat equal
  have hp' : parent < 2 ^ 64 := by omega
  have hc' : child < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hc'] at n
  change parent = (18446744073709550896 + child) % 18446744073709551616 at n
  rw [Nat.mod_eq_of_lt (by omega)] at n
  omega

private theorem syscallAddressApart {base : Address} {site : Site}
    (listed : site ∈ sites) (ordinary : site.offset ≠ sendOffset) :
    base + BitVec.ofNat 64 site.offset ≠ sendPC base := by
  intro equal
  change base + BitVec.ofNat 64 site.offset = base + BitVec.ofNat 64 88 at equal
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show site.offset < 2^64 by have := offsetSmall listed; omega)] at n
  exact ordinary n

theorem Replay.prefixWhen {place : Placement} {completion : Completion} {base stop : Address}
    {s t u : Machine} {complete head : List Observation} {allEffects headEffects : List Effect}
    (all : Replay place completion base stop s complete allEffects t)
    (bound : t.regs.get? .PC = some stop ∨ head.length ≤ complete.length)
    (part : Replay place completion base stop s head headEffects u) :
    ∃ tail tailEffects, complete = head ++ tail ∧ allEffects = headEffects ++ tailEffects ∧
      Replay place completion base stop u tail tailEffects t := by
  induction all generalizing u head headEffects with
  | done =>
    cases part with
    | done => exact ⟨[], [], rfl, rfl, .done _⟩
    | ordinaryStep _ _ _ _ active _ _ _ _ => exact (bound.elim (fun returned => active (by simp [pc, returned])) (by simp)).elim
    | enterOS _ active _ _ _ _ _ _ => exact (bound.elim (fun returned => active (by simp [pc, returned])) (by simp)).elim
    | inChild active _ _ => exact (bound.elim (fun returned => active (by simp [pc, returned])) (by simp)).elim
  | ordinaryStep site listed ordinary address active fetched decoded retired rest ih =>
    cases part with
    | done => exact ⟨_, _, rfl, rfl, .ordinaryStep site listed ordinary address active fetched decoded retired rest⟩
    | ordinaryStep other listed' _ address' _ _ _ retired' rest' =>
      cases uniqueParentSite listed listed' (Option.some.inj (address.symm.trans address'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      have smaller := bound.imp id (fun length => Nat.le_of_succ_le_succ length)
      obtain ⟨tail, effects, same, output, suffix⟩ := ih smaller rest'
      exact ⟨tail, effects, congrArg (List.cons _) same, output, suffix⟩
    | enterOS address' _ _ _ _ _ _ _ =>
      exact (syscallAddressApart listed ordinary (Option.some.inj (address.symm.trans address'))).elim
    | inChild _ next _ =>
      cases next with
      | next child member addr _ _ _ _ _ =>
        exact (parentChildAddressApart (offsetSmall listed) (childOffsetSmall member)
          (Option.some.inj (address.symm.trans addr))).elim
  | enterOS address active fetched decoded trap number flags rest ih =>
    cases part with
    | done => exact ⟨_, _, rfl, rfl, .enterOS address active fetched decoded trap number flags rest⟩
    | ordinaryStep other listed ordinary address' _ _ _ _ _ =>
      exact (syscallAddressApart listed ordinary (Option.some.inj (address'.symm.trans address))).elim
    | enterOS _ _ _ _ trap' _ _ rest' =>
      cases EStateM.Result.ok.inj (trap.symm.trans trap') |>.2
      have smaller := bound.imp id (fun length => Nat.le_of_succ_le_succ length)
      obtain ⟨tail, effects, same, output, suffix⟩ := ih smaller rest'
      exact ⟨tail, effects, congrArg (List.cons _) same, congrArg (List.cons _) output, suffix⟩
    | inChild _ next _ =>
      cases next with
      | next child member addr _ _ _ _ _ =>
        exact (parentChildAddressApart (parent := 88) (by decide) (childOffsetSmall member)
          (Option.some.inj (address.symm.trans addr))).elim
  | inChild active next rest ih =>
    cases part with
    | done => exact ⟨_, _, rfl, rfl, .inChild active next rest⟩
    | ordinaryStep other listed _ address _ _ _ _ _ =>
      cases next with
      | next child member addr _ _ _ _ _ =>
        exact (parentChildAddressApart (offsetSmall listed) (childOffsetSmall member)
          (Option.some.inj (address.symm.trans addr))).elim
    | enterOS address _ _ _ _ _ _ _ =>
      cases next with
      | next child member addr _ _ _ _ _ =>
        exact (parentChildAddressApart (parent := 88) (by decide) (childOffsetSmall member)
          (Option.some.inj (address.symm.trans addr))).elim
    | inChild _ next' rest' =>
      cases next with
      | next site listed addr _ _ _ retired tail =>
        cases next' with
        | next other listed' addr' _ _ _ retired' tail' =>
          cases Discv5.ShellSockaddr.RISCV64.Linux.same_site listed listed' (Option.some.inj (addr.symm.trans addr'))
          cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
          cases tail
          cases tail'
          have smaller := bound.imp id (fun length => Nat.le_of_succ_le_succ length)
          obtain ⟨tail, effects, same, output, suffix⟩ := ih smaller rest'
          exact ⟨tail, effects, congrArg (List.cons _) same, output, suffix⟩

theorem Replay.prefix {place : Placement} {completion : Completion} {base stop : Address}
    {s t u : Machine} {complete head : List Observation} {allEffects headEffects : List Effect}
    (all : Replay place completion base stop s complete allEffects t)
    (returned : t.regs.get? .PC = some stop)
    (part : Replay place completion base stop s head headEffects u) :
    ∃ tail tailEffects, complete = head ++ tail ∧ allEffects = headEffects ++ tailEffects ∧
      Replay place completion base stop u tail tailEffects t :=
  all.prefixWhen (.inl returned) part

theorem Replay.sameLength {place : Placement} {completion : Completion} {base stop : Address}
    {s t u : Machine} {complete head : List Observation} {allEffects headEffects : List Effect}
    (all : Replay place completion base stop s complete allEffects t)
    (part : Replay place completion base stop s head headEffects u)
    (same : head.length = complete.length) :
    t = u ∧ complete = head ∧ allEffects = headEffects := by
  obtain ⟨tail, effects, trace, output, residual⟩ := all.prefixWhen (.inr (Nat.le_of_eq same)) part
  have zero : tail.length = 0 := by
    rw [trace, List.length_append] at same
    omega
  have empty := List.length_eq_zero_iff.mp zero
  subst tail
  cases residual
  exact ⟨rfl, by simpa using trace, by simpa using output⟩

theorem Finished.unique {place : Placement} {completion : Completion}
    {s t u : Machine} {trace trace' : List Observation} {effects effects' : List Effect}
    (first : Finished place completion s t trace effects)
    (second : Finished place completion s u trace' effects') : t = u ∧ trace = trace' ∧ effects = effects' := by
  obtain ⟨tail, nextEffects, same, output, suffix⟩ := first.1.prefix first.2 second.1
  cases suffix with
  | done => exact ⟨rfl, by simpa using same, by simpa using output⟩
  | ordinaryStep _ _ _ _ active _ _ _ _ => exact (active (by simp [pc, second.2])).elim
  | enterOS _ active _ _ _ _ _ _ => exact (active (by simp [pc, second.2])).elim
  | inChild active _ _ => exact (active (by simp [pc, second.2])).elim

end Discv5.ShellSend.RISCV64.Linux
