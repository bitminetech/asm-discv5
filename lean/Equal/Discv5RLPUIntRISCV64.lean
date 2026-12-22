import Proofs.Discv5StoreBERISCV64Mapped
import Proofs.Discv5RLPUIntEthLib
import Requirements.Discv5RLPUIntRISCV64
import Proofs.Discv5RLPUIntRISCV64Replay
import Proofs.Discv5StoreBERISCV64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement patchRAM outputMemory virtualMemory)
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
  change site.offset + 2 ≤ 76 at within2
  have valid' := valid
  change base.toNat + 76 ≤ 2 ^ 64 at valid'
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
    exact address_span valid (geometry.resolve_right (fun h => by omega))
  · rw [if_neg isWord] at hg
    cases shape : site.encoding with
    | compressed _ =>
      simp only [shape, Encoding.loadEncoding] at hg
      obtain rfl := List.mem_singleton.mp hg
      exact address_span valid within2
    | base word =>
      simp only [shape, Encoding.loadEncoding] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact address_span valid within2
      · have upper : base + BitVec.ofNat 64 site.offset + 2#64 =
            base + BitVec.ofNat 64 (site.offset + 2) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        change Span (textRegion base) (base + BitVec.ofNat 64 site.offset + 2#64) 2
        rw [upper]
        exact address_span valid (geometry.resolve_right (fun h => by simp [shape, Encoding.width] at h))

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
  have aWidth : a.offset + 2 ≤ 76 := (site_geometry aSite).2.1
  have bWidth : b.offset + 2 ≤ 76 := (site_geometry bSite).2.1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2 ^ 64 by omega)] at n
  exact site_injective aSite bSite n

private theorem replay_until_unique {layout : Placement} {base stop : Address} {s a b : Machine} {xs ys : List Access}
    (first : Retires layout base s xs a) (second : Retires layout base s ys b)
    (leftReturned : a.regs.get? .PC = some stop) (rightReturned : b.regs.get? .PC = some stop)
    (leftInside : ∀ event ∈ xs, event.pc ≠ stop) (rightInside : ∀ event ∈ ys, event.pc ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ atPC _ _ _ _ _ _ =>
      exact False.elim (rightInside _ List.mem_cons_self (Option.some.inj (atPC.symm.trans leftReturned)))
  | next site valid pc fetched decoded retired preserves memory rest ih =>
    cases second with
    | done =>
      exact False.elim (leftInside _ List.mem_cons_self (Option.some.inj (pc.symm.trans rightReturned)))
    | next other otherValid otherPC _ _ otherRetired _ _ otherRest =>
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
    (entry : Entry layout s base) (index : Fin 25) (addr : Address) (byte : BitVec 8)
    (within : ∀ a b, (event base index addr byte).write = some (a,b) → (output s).Contains a) :
    Granted layout base s (event base index addr byte) := by
  have site := site_member index
  have inside : (siteAt index).offset + 2 ≤ 76 := (site_geometry site).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact in_region (region := textRegion base) entry.codeExtent (siteAt index).offset
      (by change _ < 76; omega)
  · intro granule present
    have valid := observed_granules_in_code entry.codeExtent site entry.codeAligned present
    exact ⟨valid, fun j small => entry.platform.execGrant _ (valid j small)⟩
  · intro a b h
    exact ⟨within a b h, entry.platform.writeGrant _ (within a b h)⟩

private theorem plain_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 25) (nonStore : (event base index).write = none) :
    Granted layout base s (event base index) :=
  event_granted entry index 0 0 (by intro a b h; rw [nonStore] at h; contradiction)

private theorem first_store {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 25) (isStore : index = 2 ∨ index = 7 ∨ index = 16) (byte : BitVec 8) :
    Granted layout base s (event base index (pointer s) byte) := by
  have contains : (output s).Contains (pointer s) := by
    have inside : 0 < (output s).size := by change 0 < (result s).length; simp [result, reference]
    simpa using in_region (region := output s) entry.outputExtent 0 inside
  apply event_granted entry index
  intro addr val reported
  have observed : (event base index (pointer s) byte).write = some (pointer s, byte) := by
    rcases isStore with rfl | rfl | rfl <;> rfl
  rw [observed] at reported
  exact Prod.mk.inj (Option.some.inj reported) |>.1 ▸ contains

private theorem counted_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {count : Nat} {ev : Access} (seen : ev ∈ countTrace base count) :
    Granted layout base s ev := by
  obtain ⟨cycle, repeated, h⟩ := List.mem_flatten.mp seen
  rw [List.eq_of_mem_replicate repeated] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact plain_granted entry 12 rfl
  · exact plain_granted entry 13 rfl
  · exact plain_granted entry 14 rfl

private theorem loop_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {i n : Nat} (bound : i + n ≤ (output s).size) {ev : Access}
    (seen : ev ∈ writeTrace base (inputValue s) n (pointer s + BitVec.ofNat 64 i)) :
    Granted layout base s ev := by
  induction n generalizing i with
  | zero =>
    simp only [writeTrace, List.mem_singleton] at seen
    subst ev
    exact plain_granted entry 24 rfl
  | succ n ih =>
    simp only [writeTrace, List.cons_append, List.nil_append, List.mem_cons] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | later
    · exact plain_granted entry 19 rfl
    · exact plain_granted entry 20 rfl
    · apply event_granted entry 21
      intro a byte h
      change some (pointer s + BitVec.ofNat 64 i, Discv5.StoreBE.byteAt (inputValue s) n) = some (a,byte) at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact in_region entry.outputExtent i (by omega)
    · exact plain_granted entry 22 rfl
    · exact plain_granted entry 23 rfl
    · exact ih (i := i + 1) (by omega) (by
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using later)

private theorem call_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {ev : Access} (seen : ev ∈ callTrace s base) :
    Granted layout base s ev := by
  simp only [callTrace, List.cons_append, List.nil_append, List.mem_cons] at seen
  rcases seen with rfl | rest
  · exact plain_granted entry 0 rfl
  · split at rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl | rfl | rfl
      · exact plain_granted entry 1 rfl
      · exact first_store entry 2 (.inl rfl) _
      · exact plain_granted entry 3 rfl
      · exact plain_granted entry 4 rfl
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at rest
      rcases rest with rfl | rfl | rest
      · exact plain_granted entry 5 rfl
      · exact plain_granted entry 6 rfl
      · split at rest
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
          rcases rest with rfl | rfl | rfl
          · exact first_store entry 7 (.inr (.inl rfl)) _
          · exact plain_granted entry 8 rfl
          · exact plain_granted entry 9 rfl
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false, or_assoc] at rest
          rcases rest with rfl | rfl | lengthRun | rfl | rfl | rfl | rfl | tail
          · exact plain_granted entry 10 rfl
          · exact plain_granted entry 11 rfl
          · exact counted_granted entry lengthRun
          · exact plain_granted entry 15 rfl
          · exact first_store entry 16 (.inr (.inr rfl)) _
          · exact plain_granted entry 17 rfl
          · exact plain_granted entry 18 rfl
          · have size : (output s).size = lengthBytes (inputValue s) + 1 := by
              change (reference (inputValue s)).length = _
              rw [reference_length, if_neg ‹_›]
            exact loop_granted entry (i := 1) (by omega) tail

private theorem completed {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout s base) :
    ∃ t, Completed layout base s t (callTrace s base) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨t, run, ret, out⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, out⟩
  intro ev seen eq
  exact entry.linkOutside (eq ▸ (call_granted entry seen).1)

private theorem completed_facts {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout s base) (run : Completed layout base s t trace) :
    trace = callTrace s base ∧ t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨_, expected, ptr⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := complete_unique run expected
  exact ⟨rfl, ptr⟩


private theorem same_mem_fold {layout : Placement} {a b : Machine} (same : a.mem = b.mem)
    (events : List Access) : (events.foldl (applyWrite layout) a).mem = (events.foldl (applyWrite layout) b).mem := by
  induction events generalizing a b with
  | nil => exact same
  | cons ev tl ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold applyWrite
    split
    · exact same
    · simp [patchRAM, same]

private theorem retires_memory {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (run : Retires layout base s trace t) : t.mem = (trace.foldl (applyWrite layout) s).mem := by
  induction run with
  | done => rfl
  | next site valid pc fetch decode retires keeps memory tail ih =>
    simp only [List.foldl_cons]
    exact ih.trans (same_mem_fold memory _)

private theorem count_memory (layout : Placement) (s : Machine) (base : Address) (n : Nat) :
    (countTrace base n).foldl (applyWrite layout) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countTrace, List.replicate_succ, List.flatten_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    change (countTrace base n).foldl (applyWrite layout) s = _
    exact ih

private theorem loop_memory (layout : Placement) (s : Machine) (base pointer : Address)
    (value : BitVec 64) (n : Nat) :
    (writeTrace base value n pointer).foldl (applyWrite layout) s =
      outputMemory layout s pointer (Discv5.StoreBE.encode value n) := by
  induction n generalizing s pointer with
  | zero => rfl
  | succ n ih =>
    simp only [writeTrace, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Discv5.StoreBE.encode, outputMemory]
    change (writeTrace base value n (pointer + 1#64)).foldl (applyWrite layout)
      (patchRAM s (layout.physical pointer) (Discv5.StoreBE.byteAt value n)) = _
    exact ih _ _

private theorem call_memory (layout : Placement) (s : Machine) (base : Address) :
    (callTrace s base).foldl (applyWrite layout) s = outputMemory layout s (pointer s) (result s) := by
  by_cases z : inputValue s = 0#64
  · have h : (inputValue s).toNat < 128 := by rw [z]; decide
    simp only [callTrace, if_pos z, result, reference, payload, if_pos h, List.foldl_append,
      List.foldl_cons, List.foldl_nil, outputMemory]
    rfl
  · by_cases h : (inputValue s).toNat < 128
    · simp only [callTrace, if_neg z, if_pos h, result, reference, payload,
        List.foldl_append, List.foldl_cons, List.foldl_nil, outputMemory]
      rfl
    · simp only [callTrace, if_neg z, if_neg h, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (writeTrace base (inputValue s) (lengthBytes (inputValue s)) (pointer s + 1#64)).foldl
        (applyWrite layout)
        (applyWrite layout ((countTrace base (lengthBytes (inputValue s))).foldl (applyWrite layout) s)
          (event base 16 (pointer s) (prefixByte (inputValue s)))) = _
      rw [count_memory]
      change (writeTrace base (inputValue s) (lengthBytes (inputValue s)) (pointer s + 1#64)).foldl
        (applyWrite layout) (patchRAM s (layout.physical (pointer s)) (prefixByte (inputValue s))) = _
      rw [loop_memory]
      simp only [result, reference, payload, if_neg h, outputMemory]

private theorem call_length (s : Machine) (base : Address) : (callTrace s base).length ≤ 74 := by
  have count_size (n : Nat) : (countTrace base n).length = 3 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.replicate (n+1) [event base 12, event base 13, event base 14]).flatten.length = _
      rw [List.replicate_succ, List.flatten_cons, List.length_append]
      change 3 + (countTrace base n).length = _
      omega
  have loop_size (p : Address) (n : Nat) :
      (writeTrace base (inputValue s) n p).length = 5 * n + 1 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [writeTrace, ih]; omega
  have maxCount := lengthBytes_bound (inputValue s)
  by_cases z : inputValue s = 0#64 <;> by_cases h : (inputValue s).toNat < 128 <;>
    simp [callTrace, z, h, count_size, loop_size] <;> omega

private theorem same_result {a b : Machine} (same : SamePublic a b) : result a = result b := by
  simp only [result, same.2.1]

private theorem same_trace {a b : Machine} {base : Address} (same : SamePublic a b) :
    callTrace a base = callTrace b base := by
  simp only [callTrace, same.1, same.2.1]

private theorem backing {layout : Placement} {s : Machine} {addr : Address}
    (inside : (output s).Contains addr) : OutputBacking layout s (layout.physical addr).toNat := by
  let i := addr.toNat - (pointer s).toNat
  have lower : (pointer s).toNat ≤ addr.toNat := inside.1
  have upper : addr.toNat < (pointer s).toNat + (output s).size := inside.2
  have within : i < (output s).size := by omega
  have eq : pointer s + BitVec.ofNat 64 i = addr := by
    apply BitVec.eq_of_toNat_eq
    have width := addr.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (pointer s).toNat + i < 2^64 by omega)]
    omega
  exact ⟨i, within, by rw [eq]⟩

private theorem patch_footprint {layout : Placement} {s : Machine} (addr : Nat)
    (outside : ¬OutputBacking layout s addr) :
    (outputMemory layout s (pointer s) (result s)).mem[addr]? = s.mem[addr]? :=
  Discv5.StoreBE.RISCV64.outputMemory_frame layout s (pointer s) (result s) addr
    (fun i hi eq => outside ⟨i, hi, eq⟩)

private theorem commute_peer {layout : Placement} {base : Address} {s : Machine} (m : Machine)
    (writes : List (Address × BitVec 8)) (peer : PeerWrites layout base s writes) :
    outputMemory layout (applyPhysicalWrites m writes) (pointer s) (result s) =
      applyPhysicalWrites (outputMemory layout m (pointer s) (result s)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have apart (i : Nat) (hi : i < (result s).length) : w.1 ≠ layout.physical (pointer s + BitVec.ofNat 64 i) :=
      fun eq => (peer w List.mem_cons_self).2.1 ⟨i, hi, congrArg BitVec.toNat eq⟩
    have later : PeerWrites layout base s tail := fun w hw => peer w (List.mem_cons_of_mem _ hw)
    change outputMemory layout (applyPhysicalWrites (patchRAM m w.1 w.2) tail) _ _ =
      applyPhysicalWrites (patchRAM (outputMemory layout m _ _) w.1 w.2) tail
    rw [ih _ later, Discv5.StoreBE.RISCV64.outputMemory_commute _ _ _ _ _ _ apart]

private theorem peer_mem_congr {a b : Machine} (same : a.mem = b.mem) (writes : List (Address × BitVec 8)) :
    (applyPhysicalWrites a writes).mem = (applyPhysicalWrites b writes).mem := by
  induction writes generalizing a b with
  | nil => exact same
  | cons w tail ih =>
    apply ih
    simp [patchRAM, same]

private theorem writeReads {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (i : Nat) (inside : i < (result s).length) :
    virtualMemory layout (outputMemory layout s (pointer s) (result s))
      (pointer s + BitVec.ofNat 64 i) = (result s)[i] := by
  have distinct (j k : Nat) (hj : j < (result s).length) (hk : k < (result s).length) (neq : j ≠ k) :
      layout.physical (pointer s + BitVec.ofNat 64 j) ≠ layout.physical (pointer s + BitVec.ofNat 64 k) := by
    intro eq
    have logical := entry.platform.distinct _ _ (in_region entry.outputExtent j hj)
      (in_region entry.outputExtent k hk) eq
    have mod := congrArg BitVec.toNat ((BitVec.add_right_inj (pointer s)).mp logical)
    have bound : (result s).length ≤ 9 := reference_bound _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega)] at mod
    exact neq mod
  unfold virtualMemory
  change ((outputMemory layout s (pointer s) (result s)).mem[
    (layout.physical (pointer s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [Discv5.StoreBE.RISCV64.outputMemory_get layout s (pointer s) (result s) i inside distinct]
  rfl

private theorem reference_result :
    ∀ layout s base t trace, Entry layout s base → Completed layout base s t trace →
      t.mem = (outputMemory layout s (pointer s) (result s)).mem ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  intro layout s base t trace entry run
  obtain ⟨tc, ptr⟩ := completed_facts entry run
  have mem := retires_memory run.1
  rw [tc, call_memory] at mem
  exact ⟨mem, ptr⟩

private theorem abi : requirements.abi := by
  intro layout s base t trace entry run
  have kept := run.1.keeps
  exact ⟨run.2.1, kept.protectedRegisters .x2 rfl, kept.protectedRegisters .x1 rfl, kept⟩

private theorem memory_safety : requirements.memorySafety := by
  intro layout s base t trace entry run
  have mem := (reference_result layout s base t trace entry run).1
  refine ⟨fun _ h => call_granted entry ((completed_facts entry run).1 ▸ h), ?_, ?_⟩
  · intro addr outside
    rw [mem]
    exact patch_footprint addr outside
  · constructor
    case present =>
      intro a mapped
      rw [mem]
      exact Discv5.StoreBE.RISCV64.outputMemory_present _ _ _ _ _ mapped
    intro phys metadata
    rw [mem]
    apply patch_footprint
    rintro ⟨i, hi, eq⟩
    apply metadata
    have physical : phys = layout.physical (pointer s + BitVec.ofNat 64 i) := BitVec.eq_of_toNat_eq eq
    rw [physical]
    exact entry.platform.outputOrdinary _ (in_region entry.outputExtent i hi)

private theorem termination : requirements.termination := by
  intro layout s base entry
  obtain ⟨t, run, _⟩ := completed entry
  exact ⟨t, callTrace s base, run, call_length s base, fun _ _ other => complete_unique other run⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro layout s base t trace writes entry run peer ev seen
    obtain ⟨_, exec, store⟩ := (memory_safety layout s base t trace entry run).1 ev seen
    refine ⟨?_, ?_⟩
    · intro granule hg j hj w hw
      exact (peer w hw).2.2 _ ((exec granule hg).1 j hj)
    · intro addr byte written w hw eq
      have claim := backing (layout := layout) (store addr byte written).1
      exact (peer w hw).2.1 (eq ▸ claim)
  · intro layout s base t trace writes entry run peer
    rw [commute_peer s writes peer]
    exact peer_mem_congr ((reference_result layout s base t trace entry run).1.symm) writes

private theorem public_trace : requirements.publicTrace := by
  intro layout base a b af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).1, (completed_facts eb hb).1, same_trace same]

private theorem disclosure : requirements.disclosure := by
  intro layout base a b af bf ta tb ea eb same ha hb
  obtain ⟨memA, ptrA⟩ := reference_result layout a base af ta ea ha
  obtain ⟨memB, ptrB⟩ := reference_result layout b base bf tb eb hb
  have bytes := same_result same
  refine ⟨public_trace layout base a b af bf ta tb ea eb same ha hb,
    ha.2.1.trans ((congrArg some same.2.2.1).trans hb.2.1.symm), ?_, ?_⟩
  · have size : (output a).size = (output b).size := congrArg List.length bytes
    rw [ptrA, ptrB, same.1, size]
  · intro i hi
    have validA : i < (result a).length := hi
    have validB : i < (result b).length := bytes ▸ validA
    have pa := writeReads ea i validA
    have pb := writeReads eb i validB
    unfold virtualMemory at pa pb ⊢
    rw [memA, memB, pa, pb]
    have values := congrArg (fun bs : List (BitVec 8) => bs[i]!) bytes
    simpa only [getElem!_pos (result a) i validA, getElem!_pos (result b) i validB] using values

private theorem timing : requirements.timing := by
  intro cost layout base a b af bf ta tb ea eb same ha hb
  rw [public_trace layout base a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ _ _ run => run.keeps⟩
  intro site member
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem verified : EqualStatement where
  reference := by
    intro layout s base t trace entry run
    dsimp only
    rw [ethlibReference_eq]
    exact reference_result layout s base t trace entry run
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.RLPUInt.RISCV64

theorem RISCV64.discv5_rlp_uint.equal : Discv5.RLPUInt.RISCV64.EqualStatement :=
  Discv5.RLPUInt.RISCV64.verified
