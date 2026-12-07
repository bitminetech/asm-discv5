import Proofs.Discv5ItemUIntEthLib
import Requirements.Discv5ItemUIntRISCV64
import Proofs.Discv5ItemUIntRISCV64Full

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.LoadBE.RISCV64 (granulesAt)

private theorem in_region {region : Region} (valid : region.Valid) (i : Nat) (hi : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem observed_granules_in_code {base : Address} {site : Site}
    (valid : (textRegion base).Valid) (present : site ∈ sites) (aligned : base.toNat % 4 = 0)
    {g : Address × Nat}
    (hg : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding.loadEncoding) :
    Span (textRegion base) g.1 g.2 := by
  obtain ⟨_, within2, geometry⟩ := site_geometry present
  change site.offset + 2 ≤ 78 at within2
  have valid' := valid
  change base.toNat + 80 ≤ 2 ^ 64 at valid'
  have pcNat : (base + BitVec.ofNat 64 site.offset).toNat = base.toNat + site.offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have wordAlignment : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 site.offset)) 4 =
      decide (site.offset % 4 = 0) := by
    rw [word_aligned_of_toNat, pcNat]
    have modulo : (base.toNat + site.offset) % 4 = site.offset % 4 := by omega
    rw [modulo]
  simp only [granulesAt, wordAlignment, decide_eq_true_eq] at hg
  by_cases isWord : site.offset % 4 = 0
  · rw [if_pos isWord] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact address_span valid geometry
  · rw [if_neg isWord] at hg
    cases shape : site.encoding with
    | compressed _ =>
      simp only [shape, Encoding.loadEncoding] at hg
      obtain rfl := List.mem_singleton.mp hg
      exact address_span valid (Nat.le_trans within2 (by decide))
    | base word =>
      simp only [shape, Encoding.loadEncoding] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact address_span valid (Nat.le_trans within2 (by decide))
      · have upper : base + BitVec.ofNat 64 site.offset + 2#64 =
            base + BitVec.ofNat 64 (site.offset + 2) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        change Span (textRegion base) (base + BitVec.ofNat 64 site.offset + 2#64) 2
        rw [upper]
        exact address_span valid geometry

private theorem site_injective {first second : Site} (a : first ∈ sites) (b : second ∈ sites)
    (sameOffset : first.offset = second.offset) : first = second := by
  have unique : (sites.map Site.offset).Nodup := by decide +kernel
  have pairwise := List.pairwise_map.mp unique
  exact injective pairwise a b sameOffset
where
  injective {xs : List Site} {x y : Site}
      (unique : xs.Pairwise (fun p q => p.offset ≠ q.offset))
      (first : x ∈ xs) (second : y ∈ xs) (same : x.offset = y.offset) : x = y := by
    induction xs with
    | nil => contradiction
    | cons hd tl ih =>
      obtain ⟨front, rest⟩ := List.pairwise_cons.mp unique
      rcases List.mem_cons.mp first with rfl | xmem <;> rcases List.mem_cons.mp second with rfl | ymem
      · rfl
      · exact False.elim (front _ ymem same)
      · exact False.elim (front _ xmem same.symm)
      · exact ih rest xmem ymem

private theorem equal_fetch_sites {base : Address} {s : Machine} {a b : Site}
    (aSite : a ∈ sites) (bSite : b ∈ sites)
    (pcA : s.regs.get? .PC = some (base + BitVec.ofNat 64 a.offset))
    (pcB : s.regs.get? .PC = some (base + BitVec.ofNat 64 b.offset)) : a = b := by
  have pc := Option.some.inj (pcA.symm.trans pcB)
  have shifted := congrArg (· - base) pc
  change base + BitVec.ofNat 64 a.offset - base = base + BitVec.ofNat 64 b.offset - base at shifted
  rw [BitVec.add_comm base (BitVec.ofNat 64 a.offset), BitVec.add_sub_cancel,
    BitVec.add_comm base (BitVec.ofNat 64 b.offset), BitVec.add_sub_cancel] at shifted
  have n := congrArg BitVec.toNat shifted
  have aWidth : a.offset + 2 ≤ 78 := (site_geometry aSite).2.1
  have bWidth : b.offset + 2 ≤ 78 := (site_geometry bSite).2.1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2 ^ 64 by omega)] at n
  exact site_injective aSite bSite n

private theorem replay_until_unique {base stop : Address} {s a b : Machine} {xs ys : List Access}
    (first : Retires base s xs a) (second : Retires base s ys b)
    (leftReturned : a.regs.get? .PC = some stop) (rightReturned : b.regs.get? .PC = some stop)
    (leftInside : ∀ event ∈ xs, event.pc ≠ stop) (rightInside : ∀ event ∈ ys, event.pc ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ atPC _ _ _ _ _ =>
      exact False.elim (rightInside _ List.mem_cons_self (Option.some.inj (atPC.symm.trans leftReturned)))
  | next site valid pc fetched decoded retired preserves rest ih =>
    cases second with
    | done =>
      exact False.elim (leftInside _ List.mem_cons_self (Option.some.inj (pc.symm.trans rightReturned)))
    | next other otherValid otherPC _ _ otherRetired _ otherRest =>
      cases equal_fetch_sites valid otherValid pc otherPC
      have states : _ := EStateM.Result.ok.inj (retired.symm.trans otherRetired)
      cases states.2
      obtain ⟨rfl, rfl⟩ := ih otherRest leftReturned rightReturned
        (fun a ha => leftInside a (List.mem_cons_of_mem _ ha))
        (fun a ha => rightInside a (List.mem_cons_of_mem _ ha))
      exact ⟨rfl, rfl⟩

private theorem complete_unique {layout : Placement} {base : Address} {s a b : Machine} {xs ys : List Access}
    (ha : Completed layout base s a xs) (hb : Completed layout base s b ys) : a = b ∧ xs = ys :=
  replay_until_unique ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2


private theorem event_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 26) (access : Option (Address × Nat))
    (within : ∀ a w, access = some (a, w) → DataGranted layout s a w) :
    Granted layout base s (event base index access) := by
  have site := site_member index
  have inside : (siteAt index).offset + 2 ≤ 78 := (site_geometry site).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact in_region (region := textRegion base) entry.fetch.codeExtent (siteAt index).offset
      (by change _ < 80; omega)
  · intro granule present
    have valid := observed_granules_in_code entry.fetch.codeExtent site entry.fetch.codeAligned present
    exact ⟨valid, fun j small => entry.executeGrant _ (valid j small)⟩
  · intro a width h
    have loan := within a width h
    exact ⟨loan, entry.dataGrant a width loan⟩

private theorem plain_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 26) : Granted layout base s (event base index) :=
  event_granted entry index none (by intro _ _ h; contradiction)

private theorem read_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 26) {a : Address} {w : Nat}
    (loan : DataGranted layout s a w) : Granted layout base s (event base index (some (a, w))) := by
  apply event_granted entry index
  intro a' w' h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact loan

private theorem loop_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (parsed : parsedBytes layout s)
    {i n : Nat} (bounds : i + n ≤ (length layout s).toNat) {ev : Access}
    (inLoop : ev ∈ loopTrace base (payloadAddress layout s + BitVec.ofNat 64 i) n) :
    Granted layout base s ev := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    simp only [loopTrace, List.cons_append, List.nil_append, List.mem_cons] at inLoop
    rcases inLoop with rfl | rfl | rfl | rfl | rfl | rfl | after
    · exact read_granted entry 18 (.payload parsed i (by omega))
    · exact plain_granted entry 19
    · exact plain_granted entry 20
    · exact plain_granted entry 21
    · exact plain_granted entry 22
    · exact plain_granted entry 23
    · apply ih (i := i + 1) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem trace_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {ev : Access} (seen : ev ∈ trace layout s base) :
    Granted layout base s ev := by
  unfold trace at seen
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with (rfl | rfl | rfl) | after
  · exact plain_granted entry 0
  · exact plain_granted entry 1
  · exact plain_granted entry 2
  by_cases absent : item s = 0#64
  · rw [if_pos absent] at after
    obtain rfl := List.mem_singleton.mp after
    exact plain_granted entry 25
  rw [if_neg absent] at after
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
  rcases after with (rfl | rfl | rfl) | after
  · exact read_granted entry 3 (.kind absent)
  · exact plain_granted entry 4
  · exact plain_granted entry 5
  by_cases tag : kind layout s = 1#64
  case neg =>
    rw [if_pos tag] at after
    obtain rfl := List.mem_singleton.mp after
    exact plain_granted entry 25
  have correct : ¬kind layout s ≠ 1#64 := fun h => h tag
  rw [if_neg correct] at after
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
  rcases after with (rfl | rfl | rfl) | after
  · exact read_granted entry 6 (.length absent tag)
  · exact plain_granted entry 7
  · exact plain_granted entry 8
  by_cases oversized : 8 < (length layout s).toNat
  · rw [if_pos oversized] at after
    obtain rfl := List.mem_singleton.mp after
    exact plain_granted entry 25
  rw [if_neg oversized] at after
  have parsed : parsedBytes layout s := ⟨absent, tag, Nat.le_of_not_gt oversized⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
  rcases after with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | after
  · exact read_granted entry 9 (.offset parsed)
  · exact plain_granted entry 10
  · exact plain_granted entry 11
  · exact plain_granted entry 12
  · exact plain_granted entry 13
  · exact plain_granted entry 14
  · exact plain_granted entry 15
  by_cases empty : length layout s = 0#64
  · rw [if_pos empty] at after
    simp only [List.mem_cons, List.not_mem_nil, or_false] at after
    rcases after with rfl | rfl
    · exact plain_granted entry 24
    · exact plain_granted entry 25
  rw [if_neg empty] at after
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
  rcases after with (rfl | rfl) | after
  · have positive : 0 < (length layout s).toNat := by
      apply Nat.pos_of_ne_zero
      intro h
      exact empty (BitVec.eq_of_toNat_eq h)
    apply read_granted entry 16
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (DataGranted.payload parsed 0 positive)
  · exact plain_granted entry 17
  split at after
  · obtain rfl := List.mem_singleton.mp after
    exact plain_granted entry 25
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
    rcases after with loop | rfl | rfl
    · have h := loop_granted entry parsed (i := 0) (n := (length layout s).toNat) (ev := ev) (by omega)
      exact h (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using loop)
    · exact plain_granted entry 24
    · exact plain_granted entry 25

private theorem trace_bound (layout : Placement) (s : Machine) (base : Address) :
    (trace layout s base).length ≤ 68 := by
  unfold trace
  repeat first
    | split
    | (simp only [loopTrace_length, List.length_append, List.length_cons, List.length_nil]; omega)

private theorem canonical {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) :
    ∃ t, Completed layout base s t (trace layout s base) ∧
      t.regs.get? .x10 = some (returnedValue layout s) ∧
      t.regs.get? .x11 = some (returnedStatus layout s) := by
  obtain ⟨t, run, returned, value, status⟩ := replay entry
  exact ⟨t, ⟨run, returned, fun ev heq same => entry.linkOutside (same ▸ (trace_granted entry heq).1)⟩,
    value, status⟩

private theorem trace_is_canonical {layout : Placement} {base : Address} {s t : Machine} {ts : List Access}
    (entry : Entry layout s base) (done : Completed layout base s t ts) : ts = trace layout s base := by
  obtain ⟨expected, complete, _, _⟩ := canonical entry
  exact (complete_unique done complete).2

private theorem returned_is_reference {layout : Placement} {base : Address} {s t : Machine} {ts : List Access}
    (entry : Entry layout s base) (done : Completed layout base s t ts) :
    t.regs.get? .x10 = some (returnedValue layout s) ∧ t.regs.get? .x11 = some (returnedStatus layout s) := by
  obtain ⟨expected, complete, value, status⟩ := canonical entry
  rw [(complete_unique done complete).1]
  exact ⟨value, status⟩

private theorem same_observables {layout : Placement} {base : Address} {a b : Machine}
    (pub : SamePublic layout a b) :
    trace layout a base = trace layout b base ∧
      returnedValue layout a = returnedValue layout b ∧ returnedStatus layout a = returnedStatus layout b := by
  obtain ⟨scratchEq, itemEq, _, _, tags, sizes, payloads⟩ := pub
  by_cases absent : item a = 0#64
  · have absentB := itemEq ▸ absent
    simp [trace, returnedValue, returnedStatus, result, reference, absent, absentB, scratchEq]
  have presentB : item b ≠ 0#64 := itemEq ▸ absent
  have sameTag := tags absent
  by_cases tag : kind layout a = 1#64
  case neg =>
    have wrongB : kind layout b ≠ 1#64 := sameTag ▸ tag
    simp [trace, returnedValue, returnedStatus, result, reference, absent, presentB, itemEq, tag, wrongB, scratchEq]
  have tagB := sameTag ▸ tag
  have sameLength := sizes absent tag
  by_cases oversized : 8 < (length layout a).toNat
  · have oversizedB := sameLength ▸ oversized
    simp [trace, returnedValue, returnedStatus, result, reference, absent, presentB, itemEq, tag, tagB,
      oversized, oversizedB, scratchEq]
  have sizedB := sameLength ▸ oversized
  by_cases empty : length layout a = 0#64
  · have emptyB := sameLength ▸ empty
    simp [trace, returnedValue, returnedStatus, result, reference, absent, presentB, itemEq, tag, tagB,
      oversized, sizedB, empty, emptyB]
  have fullB := sameLength ▸ empty
  have parsed : parsedBytes layout a := ⟨absent, tag, Nat.le_of_not_gt oversized⟩
  obtain ⟨offsetEq, payloadEq⟩ := payloads parsed
  have addrEq : payloadAddress layout a = payloadAddress layout b := by
    simp only [payloadAddress, scratchEq, offsetEq]
  have firstEq : (codeView layout a).byteAt (payloadAddress layout a) =
      (codeView layout b).byteAt (payloadAddress layout b) := by
    have sameHead := congrArg List.head? payloadEq
    change (readBytes _ _ (length layout a).toNat).head? = (readBytes _ _ (length layout b).toNat).head? at sameHead
    rw [← sameLength] at sameHead
    cases cnt : (length layout a).toNat with
    | zero => exact False.elim (empty (BitVec.eq_of_toNat_eq cnt))
    | succ n =>
      rw [cnt] at sameHead
      exact Option.some.inj sameHead
  simp only [trace, firstEq]
  simp [returnedValue, returnedStatus, result, reference, absent, presentB, itemEq, tag, tagB,
    oversized, sizedB, empty, fullB, sameLength, addrEq, payloadEq]

private theorem peer_memory (a b : Machine) (same : a.mem = b.mem) (writes : List (Address × BitVec 8)) :
    (applyPhysicalWrites a writes).mem = (applyPhysicalWrites b writes).mem := by
  induction writes generalizing a b with
  | nil => exact same
  | cons change rest ih =>
    apply ih
    change (a.mem.insert change.1.toNat change.2) = (b.mem.insert change.1.toNat change.2)
    rw [same]

private theorem only_leaf {site : Site} (inImage : site ∈ sites) : LeafInstruction site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

private theorem same_completed_trace {layout : Placement} {base : Address} {a b af bf : Machine} {ta tb : List Access}
    (left : Entry layout a base) (right : Entry layout b base) (pub : SamePublic layout a b)
    (ca : Completed layout base a af ta) (cb : Completed layout base b bf tb) : ta = tb := by
  rw [trace_is_canonical left ca, trace_is_canonical right cb]
  exact (same_observables (base := base) pub).1

private theorem payload_length (mapping : LinuxMapping) (address : Address) (n : Nat) :
    (readBytes mapping address n).length = n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

private theorem ethlib_result_eq (layout : Placement) (s : Machine) : ethlibResult layout s = result layout s := by
  unfold ethlibResult result
  apply ethlibReference_eq
  intro described same
  split at same
  · contradiction
  · cases same
    exact payload_length _ _ _

theorem all_obligations : EqualStatement where
  reference := by
    intro layout s base t trace entry run
    rw [ethlibValue, ethlibStatus, ethlib_result_eq]
    exact returned_is_reference entry run
  abi := by
    intro layout s base t ts entry done
    have env := done.1.keeps
    exact ⟨done.2.1, env.protectedRegisters .x2 rfl, env.protectedRegisters .x1 rfl, env⟩
  memorySafety := by
    intro layout s base t ts entry done
    refine ⟨?_, done.1.keeps.memory⟩
    rw [trace_is_canonical entry done]
    exact fun _ h => trace_granted entry h
  termination := by
    intro layout s base entry
    obtain ⟨t, done, _, _⟩ := canonical entry
    exact ⟨t, trace layout s base, done, trace_bound layout s base, fun _ _ h => complete_unique h done⟩
  concurrency := by
    constructor
    · intro layout s base t ts writes entry done peers ev seen
      have grant := trace_granted entry ((trace_is_canonical entry done) ▸ seen)
      exact ⟨fun g hg j hj w hw => (peers w hw).2.1 _ ((grant.2.1 g hg).1 j hj),
        fun a width read j hj w hw => (peers w hw).2.2 a width (grant.2.2 a width read).1 j hj⟩
    · exact fun _ _ _ _ _ writes _ done => peer_memory _ _ done.1.keeps.memory writes
  publicTrace := fun _ _ _ _ _ _ _ _ left right pub ca cb => same_completed_trace left right pub ca cb
  disclosure := by
    intro layout base a b af bf ta tb left right pub ca cb
    have ⟨valueA, statusA⟩ := returned_is_reference left ca
    have ⟨valueB, statusB⟩ := returned_is_reference right cb
    have ⟨_, val, st⟩ := same_observables (base := base) pub
    refine ⟨same_completed_trace left right pub ca cb, ?_, ?_, ?_⟩
    · rw [ca.2.1, cb.2.1, pub.2.2.1]
    · rw [valueA, valueB, val]
    · rw [statusA, statusB, st]
  timing := by
    intro cost layout base a b af bf ta tb left right pub ca cb
    rw [same_completed_trace left right pub ca cb]
  effects := ⟨fun _ h => only_leaf h, fun _ _ _ _ run => run.keeps⟩

end Discv5.ItemUInt.RISCV64

theorem RISCV64.discv5_item_uint.equal : Discv5.ItemUInt.RISCV64.EqualStatement :=
  Discv5.ItemUInt.RISCV64.all_obligations
