import Proofs.Discv5RLPBytesEthLib
import Requirements.Discv5RLPBytesRISCV64
import Proofs.Discv5RLPBytesRISCV64Replay
import Proofs.Discv5CopyRISCV64Contract
import Proofs.Discv5CopyRISCV64Mapped

set_option linter.unusedSimpArgs false

namespace Discv5.RLPBytes.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64 (Placement virtualMemory outputMemory codeView)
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
  obtain ⟨_, _, within4⟩ := site_geometry present
  have within2 : site.offset + 2 ≤ 112 := by omega
  have valid' := valid
  change base.toNat + 112 ≤ 2 ^ 64 at valid'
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
    exact address_span valid within4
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
        exact address_span valid within4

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
  have aWidth := (site_geometry aSite).2.2
  have bWidth := (site_geometry bSite).2.2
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
    (entry : Entry layout s base) (index : Fin 36) (addr : Address) (byte : BitVec 8)
    (reads : ∀ a, (event base index addr byte).read = some a → (input s).Contains a)
    (writes : ∀ a b, (event base index addr byte).write = some (a,b) → (output layout s).Contains a) :
    Granted layout base s (event base index addr byte) := by
  have site := site_member index
  have inside := (site_geometry site).2.2
  refine ⟨?_, ?_, fun a h => ⟨reads a h,entry.platform.readGrant _ (reads a h)⟩,
    fun a b h => ⟨writes a b h,entry.platform.writeGrant _ (writes a b h)⟩⟩
  · exact in_region (region := textRegion base) entry.codeExtent (siteAt index).offset
      (by change _ < 112; omega)
  · intro granule present
    have valid := observed_granules_in_code entry.codeExtent site entry.codeAligned present
    exact ⟨valid, fun j small => entry.platform.execGrant _ (valid j small)⟩

private theorem plain_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 36)
    (noRead : (event base index).read = none) (noWrite : (event base index).write = none) :
    Granted layout base s (event base index) :=
  event_granted entry index 0 0 (by intro a h; rw [noRead] at h; contradiction)
    (by intro a b h; rw [noWrite] at h; contradiction)

private theorem load_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 36) (which : index = 2 ∨ index = 29) (addr : Address)
    (inside : (input s).Contains addr) : Granted layout base s (event base index addr) := by
  apply event_granted entry index
  · intro a read
    have eq : (event base index addr).read = some addr := by rcases which with rfl | rfl <;> rfl
    rw [eq] at read
    exact (Option.some.inj read) ▸ inside
  · intro a b h
    rcases which with rfl | rfl <;> contradiction

private theorem store_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 36)
    (which : index = 5 ∨ index = 11 ∨ index = 20 ∨ index = 25 ∨ index = 30)
    (addr : Address) (byte : BitVec 8) (inside : (output layout s).Contains addr) :
    Granted layout base s (event base index addr byte) := by
  apply event_granted entry index
  · intro a read
    rcases which with rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro a b write
    have eq : (event base index addr byte).write = some (addr,byte) := by
      rcases which with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [eq] at write
    exact (Prod.mk.inj (Option.some.inj write)).1 ▸ inside

private theorem first_store {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (index : Fin 36)
    (which : index = 5 ∨ index = 11 ∨ index = 20 ∨ index = 25 ∨ index = 30) (byte : BitVec 8) :
    Granted layout base s (event base index (pointer s) byte) := by
  apply store_granted entry index which
  have positive : 0 < (output layout s).size := by
    change 0 < (result layout s).length
    by_cases h : literal layout s
    · rw [literal_result h]; exact Nat.zero_lt_succ _
    · rw [general_result h, List.length_append, header_length]; split <;> omega
  simpa [output] using in_region entry.outputExtent 0 positive

private theorem counted_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {count : Nat} {ev : Access} (seen : ev ∈ countTrace base count) :
    Granted layout base s ev := by
  obtain ⟨cycle, repeated, h⟩ := List.mem_flatten.mp seen
  rw [List.eq_of_mem_replicate repeated] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact plain_granted entry 16 rfl rfl
  · exact plain_granted entry 17 rfl rfl
  · exact plain_granted entry 18 rfl rfl

private theorem width_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {i n : Nat} (fit : i+n ≤ (output layout s).size) {ev : Access}
    (seen : ev ∈ writeTrace base (inputValue s) n (pointer s + BitVec.ofNat 64 i)) :
    Granted layout base s ev := by
  induction n generalizing i with
  | zero => simp [writeTrace] at seen
  | succ n ih =>
    simp only [writeTrace,List.cons_append,List.nil_append,List.mem_cons] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rest
    · exact plain_granted entry 23 rfl rfl
    · exact plain_granted entry 24 rfl rfl
    · exact store_granted entry 25 (.inr (.inr (.inr (.inl rfl)))) _ _
        (in_region entry.outputExtent i (by omega))
    · exact plain_granted entry 26 rfl rfl
    · exact plain_granted entry 27 rfl rfl
    · exact ih (i := i+1) (by omega) (by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using rest)

private theorem copy_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {w r : Nat} {bytes : List (BitVec 8)} {ev : Access}
    (fitW : w + bytes.length ≤ (output layout s).size) (fitR : r + bytes.length ≤ (input s).size)
    (seen : ev ∈ copyTrace base (pointer s + BitVec.ofNat 64 w) (source s + BitVec.ofNat 64 r) bytes) :
    Granted layout base s ev := by
  induction bytes generalizing w r with
  | nil =>
    simp only [copyTrace,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact plain_granted entry 28 rfl rfl
    · exact plain_granted entry 35 rfl rfl
  | cons b bs ih =>
    simp only [copyTrace,List.cons_append,List.nil_append,List.mem_cons] at seen
    have nr : r < (input s).size := by simp only [List.length_cons] at fitR; omega
    have nw : w < (output layout s).size := by simp only [List.length_cons] at fitW; omega
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
    · exact plain_granted entry 28 rfl rfl
    · exact load_granted entry 29 (.inr rfl) _ (in_region entry.inputExtent r nr)
    · exact store_granted entry 30 (.inr (.inr (.inr (.inr rfl)))) _ _ (in_region entry.outputExtent w nw)
    · exact plain_granted entry 31 rfl rfl
    · exact plain_granted entry 32 rfl rfl
    · exact plain_granted entry 33 rfl rfl
    · exact plain_granted entry 34 rfl rfl
    · exact ih (w := w+1) (r := r+1) (by simp only [List.length_cons] at fitW; omega)
        (by simp only [List.length_cons] at fitR; omega) (by simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rest)

private theorem general_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (h : ¬literal layout s) {ev : Access}
    (seen : ev ∈ [event base 8, event base 9] ++ headerTrace base (pointer s) (inputValue s) ++
      copyTrace base (pointer s + BitVec.ofNat 64 (header (inputValue s)).length) (source s) (dataBytes layout s)) :
    Granted layout base s ev := by
  have size : (output layout s).size = (header (inputValue s)).length + (dataBytes layout s).length := by
    change (result layout s).length = _
    rw [general_result h,List.length_append]
  rcases List.mem_append.mp seen with head | tail
  · rcases List.mem_append.mp head with first | portion
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl
      · exact plain_granted entry 8 rfl rfl
      · exact plain_granted entry 9 rfl rfl
    · by_cases small : (inputValue s).toNat ≤ 55
      · simp only [headerTrace, if_pos small,List.mem_cons,List.not_mem_nil,or_false] at portion
        rcases portion with rfl | rfl | rfl | rfl
        · exact plain_granted entry 10 rfl rfl
        · exact first_store entry 11 (.inr (.inl rfl)) _
        · exact plain_granted entry 12 rfl rfl
        · exact plain_granted entry 13 rfl rfl
      · simp only [headerTrace, if_neg small,List.cons_append,List.nil_append,List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false, false_or, or_assoc] at portion
        rcases portion with rfl | rfl | count | rfl | rfl | rfl | rfl | tail
        · exact plain_granted entry 14 rfl rfl
        · exact plain_granted entry 15 rfl rfl
        · exact counted_granted entry count
        · exact plain_granted entry 19 rfl rfl
        · exact first_store entry 20 (.inr (.inr (.inl rfl))) _
        · exact plain_granted entry 21 rfl rfl
        · exact plain_granted entry 22 rfl rfl
        · exact width_granted entry (i := 1) (n := lengthBytes (inputValue s))
            (by rw [size,header_length,if_neg small]; omega) tail
  · exact copy_granted entry (r := 0) (w := (header (inputValue s)).length)
      (bytes := dataBytes layout s) (by omega)
      (by change 0 + (dataBytes layout s).length ≤ (inputValue s).toNat; rw [data_length]; omega)
      (by simpa using tail)

private theorem call_granted {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) {ev : Access} (seen : ev ∈ callTrace layout s base) : Granted layout base s ev := by
  simp only [callTrace,List.cons_append,List.nil_append,List.mem_cons] at seen
  rcases seen with rfl | rfl | rest
  · exact plain_granted entry 0 rfl rfl
  · exact plain_granted entry 1 rfl rfl
  · by_cases one : inputValue s = 1#64
    · simp only [one,if_true,true_and,List.cons_append,List.nil_append,List.mem_cons] at rest
      rcases rest with rfl | rfl | rfl | tail
      · have inside : 0 < (input s).size := by change 0 < (inputValue s).toNat; rw [one]; decide
        exact load_granted entry 2 (.inl rfl) _ (by simpa [input] using in_region entry.inputExtent 0 inside)
      · exact plain_granted entry 3 rfl rfl
      · exact plain_granted entry 4 rfl rfl
      · by_cases small : (virtualMemory layout s (source s)).toNat < 128
        · simp only [codeView,if_pos small,List.mem_cons,List.not_mem_nil,or_false] at tail
          rcases tail with rfl | rfl | rfl
          · exact first_store entry 5 (.inl rfl) _
          · exact plain_granted entry 6 rfl rfl
          · exact plain_granted entry 7 rfl rfl
        · exact general_granted entry (fun h => small h.2)
            (by simpa [codeView,one,small,List.append_assoc] using tail)
    · exact general_granted entry (fun h => one h.1) (by simpa [one,List.append_assoc] using rest)

private theorem completed {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout s base) :
    ∃ t, Completed layout base s t (callTrace layout s base) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
  obtain ⟨t, run, ret, out⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, out⟩
  intro ev seen eq
  exact entry.linkOutside (eq ▸ (call_granted entry seen).1)

theorem completed_registers {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout s base) (run : Completed layout base s t trace) : Retains s t := by
  obtain ⟨u,execution,ret,_⟩ := replay_registers entry
  have full : Completed layout base s u (callTrace layout s base) := by
    refine ⟨execution.retires,ret,?_⟩
    intro ev hit eq
    exact entry.linkOutside (eq ▸ (call_granted entry hit).1)
  exact (complete_unique run full).1.symm ▸ execution.present

theorem completed_facts {layout : Placement} {base : Address} {s t : Machine} {trace : List Access}
    (entry : Entry layout s base) (run : Completed layout base s t trace) :
    trace = callTrace layout s base ∧ t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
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
    exact ih

private theorem loop_memory (layout : Placement) (s : Machine) (base pointer : Address)
    (value : BitVec 64) (n : Nat) :
    (writeTrace base value n pointer).foldl (applyWrite layout) s =
      outputMemory layout s pointer (Discv5.StoreBE.encode value n) := by
  induction n generalizing s pointer with
  | zero => rfl
  | succ n ih =>
    simp only [writeTrace,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Discv5.StoreBE.encode,outputMemory]
    exact ih _ _

private theorem header_memory (layout : Placement) (s : Machine) (base p : Address) (v : BitVec 64) :
    (headerTrace base p v).foldl (applyWrite layout) s = outputMemory layout s p (header v) := by
  by_cases small : v.toNat ≤ 55
  · simp only [headerTrace,if_pos small, List.foldl_cons,List.foldl_nil,header,
      Discv5.RLPHeader.reference,Discv5.RLPHeader.payload]
    rfl
  · simp only [headerTrace, if_neg small,List.foldl_cons,List.foldl_nil,List.foldl_append]
    change (writeTrace base v (lengthBytes v) (p + 1#64)).foldl (applyWrite layout)
      (patchRAM ((countTrace base (lengthBytes v)).foldl (applyWrite layout) s) (layout.physical p)
        (Discv5.RLPHeader.prefixByte v 0x80#64)) = _
    rw [count_memory,loop_memory]
    simp only [header,Discv5.RLPHeader.reference,Discv5.RLPHeader.payload,if_neg small,outputMemory]

private theorem copy_memory (layout : Placement) (s : Machine) (base p q : Address) (bs : List (BitVec 8)) :
    (copyTrace base p q bs).foldl (applyWrite layout) s = outputMemory layout s p bs := by
  induction bs generalizing s p q with
  | nil => rfl
  | cons b bs ih =>
    simp only [copyTrace,List.foldl_append,List.foldl_cons,List.foldl_nil,outputMemory]
    exact ih _ _ _

private theorem append_memory (layout : Placement) (s : Machine) (p : Address)
    (front tail : List (BitVec 8)) :
    outputMemory layout s p (front ++ tail) =
      outputMemory layout (outputMemory layout s p front) (p + BitVec.ofNat 64 front.length) tail := by
  induction front generalizing s p with
  | nil => simp [outputMemory]
  | cons b front ih =>
    simp only [List.cons_append,List.length_cons,outputMemory]
    rw [ih,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm]

private theorem call_memory (layout : Placement) (s : Machine) (base : Address) :
    (callTrace layout s base).foldl (applyWrite layout) s = outputMemory layout s (pointer s) (result layout s) := by
  have common (h : ¬literal layout s) :
      (headerTrace base (pointer s) (inputValue s) ++ copyTrace base
        (pointer s + BitVec.ofNat 64 (header (inputValue s)).length) (source s) (dataBytes layout s)).foldl
        (applyWrite layout) s = outputMemory layout s (pointer s) (result layout s) := by
    rw [List.foldl_append,header_memory,copy_memory,general_result h,append_memory]
  by_cases one : inputValue s = 1#64
  · by_cases b : (virtualMemory layout s (source s)).toNat < 128
    · rw [literal_result ⟨one,b⟩]
      simp only [callTrace,one,if_true,true_and,codeView,if_pos b,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
    · have h := common (fun h => b h.2)
      simp only [List.foldl_append] at h
      simp only [callTrace,one,if_true,true_and,codeView,if_neg b,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simpa only [one] using h
  · have h := common (fun h => one h.1)
    simp only [List.foldl_append] at h
    simp only [callTrace,one,if_false,false_and,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact h

private theorem call_length (layout : Placement) (s : Machine) (base : Address) :
    (callTrace layout s base).length ≤ 79 + 7 * (inputValue s).toNat := by
  have count_size (n : Nat) : (countTrace base n).length = 3 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.replicate (n+1) [event base 16,event base 17,event base 18]).flatten.length = _
      rw [List.replicate_succ, List.flatten_cons, List.length_append]
      change 3 + (countTrace base n).length = _
      omega
  have loop_size (p : Address) (n : Nat) : (writeTrace base (inputValue s) n p).length = 5*n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [writeTrace,ih]; omega
  have copy_size (p q : Address) (bytes : List (BitVec 8)) :
      (copyTrace base p q bytes).length = 7*bytes.length+2 := by
    induction bytes generalizing p q with
    | nil => rfl
    | cons b bs ih => simp [copyTrace,ih]; omega
  have bound : lengthBytes (inputValue s) ≤ 8 := Discv5.RLPHeader.lengthBytes_bound _
  by_cases one : inputValue s = 1#64 <;>
    by_cases b : (virtualMemory layout s (source s)).toNat < 128 <;>
    by_cases small : (inputValue s).toNat ≤ 55 <;>
    simp [callTrace,one,b,small,codeView,headerTrace,count_size,loop_size,copy_size,data_length] <;> omega

private theorem same_result {layout : Placement} {a b : Machine} (same : SamePublic layout a b) :
    result layout a = result layout b :=
  congrArg reference same.2.2.2.1

private theorem same_trace {layout : Placement} {a b : Machine} {base : Address} (same : SamePublic layout a b) :
    callTrace layout a base = callTrace layout b base := by
  simp only [callTrace,codeView]
  by_cases one : inputValue a = 1#64
  · have other : inputValue b = 1#64 := same.2.2.1.symm.trans one
    have data := same.2.2.2.1
    rw [data_one one,data_one other] at data
    rw [(List.cons.inj data).1,same.1,same.2.1,same.2.2.1,same.2.2.2.1]
  · have other : inputValue b ≠ 1#64 := fun h => one (same.2.2.1.trans h)
    simp only [one,other,if_false,false_and]
    rw [same.1,same.2.1,same.2.2.1,same.2.2.2.1]

private theorem backing {layout : Placement} {s : Machine} {addr : Address}
    (inside : (output layout s).Contains addr) : OutputBacking layout s (layout.physical addr).toNat := by
  let i := addr.toNat - (pointer s).toNat
  have lower : (pointer s).toNat ≤ addr.toNat := inside.1
  have upper : addr.toNat < (pointer s).toNat + (output layout s).size := inside.2
  have within : i < (output layout s).size := by omega
  have eq : pointer s + BitVec.ofNat 64 i = addr := by
    apply BitVec.eq_of_toNat_eq
    have width := addr.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (pointer s).toNat + i < 2^64 by omega)]
    omega
  exact ⟨i, within, by rw [eq]⟩

private theorem patch_footprint {layout : Placement} {s : Machine} (addr : Nat)
    (outside : ¬OutputBacking layout s addr) :
    (outputMemory layout s (pointer s) (result layout s)).mem[addr]? = s.mem[addr]? :=
  Discv5.Copy.RISCV64.outputMemory_frame layout s (pointer s) (result layout s) addr
    (fun i hi eq => outside ⟨i, hi, eq⟩)

private theorem commute_peer {layout : Placement} {base : Address} {s : Machine} (m : Machine)
    (writes : List (Address × BitVec 8)) (peer : PeerWrites layout base s writes) :
    outputMemory layout (applyPhysicalWrites m writes) (pointer s) (result layout s) =
      applyPhysicalWrites (outputMemory layout m (pointer s) (result layout s)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have apart (i : Nat) (hi : i < (result layout s).length) : w.1 ≠ layout.physical (pointer s + BitVec.ofNat 64 i) :=
      fun eq => (peer w List.mem_cons_self).2.1 ⟨i, hi, congrArg BitVec.toNat eq⟩
    have later : PeerWrites layout base s tail := fun w hw => peer w (List.mem_cons_of_mem _ hw)
    change outputMemory layout (applyPhysicalWrites (patchRAM m w.1 w.2) tail) _ _ =
      applyPhysicalWrites (patchRAM (outputMemory layout m _ _) w.1 w.2) tail
    rw [ih _ later, Discv5.Copy.RISCV64.outputMemory_commute _ _ _ _ _ _ apart]

private theorem peer_mem_congr {a b : Machine} (same : a.mem = b.mem) (writes : List (Address × BitVec 8)) :
    (applyPhysicalWrites a writes).mem = (applyPhysicalWrites b writes).mem := by
  induction writes generalizing a b with
  | nil => exact same
  | cons w tail ih =>
    apply ih
    simp [patchRAM, same]

private theorem writeReads {layout : Placement} {base : Address} {s : Machine}
    (entry : Entry layout s base) (i : Nat) (inside : i < (result layout s).length) :
    virtualMemory layout (outputMemory layout s (pointer s) (result layout s))
      (pointer s + BitVec.ofNat 64 i) = (result layout s)[i] := by
  have distinct (j k : Nat) (hj : j < (result layout s).length) (hk : k < (result layout s).length) (neq : j ≠ k) :
      layout.physical (pointer s + BitVec.ofNat 64 j) ≠ layout.physical (pointer s + BitVec.ofNat 64 k) := by
    intro eq
    have logical := entry.platform.distinct _ _ (in_region entry.outputExtent j hj)
      (in_region entry.outputExtent k hk) eq
    have mod := congrArg BitVec.toNat ((BitVec.add_right_inj (pointer s)).mp logical)
    have bound := entry.outputExtent
    change (pointer s).toNat + (result layout s).length ≤ 2^64 at bound
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega)] at mod
    exact neq mod
  unfold virtualMemory
  change ((outputMemory layout s (pointer s) (result layout s)).mem[
    (layout.physical (pointer s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [Discv5.Copy.RISCV64.outputMemory_get layout s (pointer s) (result layout s) i inside distinct]
  rfl

private theorem reference_result :
    ∀ layout s base t trace, Entry layout s base → Completed layout base s t trace →
      t.mem = (outputMemory layout s (pointer s) (result layout s)).mem ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
  intro layout s base t trace entry run
  obtain ⟨tc, ptr⟩ := completed_facts entry run
  have mem := retires_memory run.1
  rw [tc, call_memory] at mem
  exact ⟨mem, ptr⟩

private theorem ethlib_reference_result : requirements.reference := by
  intro layout s base t trace entry run
  have fits : (dataBytes layout s).length < 2^64 := by
    rw [data_length layout s]
    exact (inputValue s).isLt
  exact ⟨result layout s, ethlib_equivalent (dataBytes layout s) fits, reference_result layout s base t trace entry run⟩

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
      exact Discv5.Copy.RISCV64.outputMemory_present _ _ _ _ _ mapped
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
  exact ⟨t, callTrace layout s base, run, call_length layout s base, fun _ _ other => complete_unique other run⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro layout s base t trace writes entry run peer ev seen
    obtain ⟨_, exec, load, store⟩ := (memory_safety layout s base t trace entry run).1 ev seen
    refine ⟨?_, ?_, ?_⟩
    · intro granule hg j hj w hw
      exact (peer w hw).2.2.1 _ ((exec granule hg).1 j hj)
    · intro addr read w hw
      exact (peer w hw).2.2.2 _ (load addr read).1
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
    ha.2.1.trans ((congrArg some same.2.2.2.2.1).trans hb.2.1.symm), ?_, ?_⟩
  · have size : (output layout a).size = (output layout b).size := congrArg List.length bytes
    rw [ptrA, ptrB, same.1, size]
  · intro i hi
    have validA : i < (result layout a).length := hi
    have validB : i < (result layout b).length := bytes ▸ validA
    have pa := writeReads ea i validA
    have pb := writeReads eb i validB
    unfold virtualMemory at pa pb ⊢
    rw [memA, memB, pa, pb]
    have values := congrArg (fun bs : List (BitVec 8) => bs[i]!) bytes
    simpa only [getElem!_pos (result layout a) i validA, getElem!_pos (result layout b) i validB] using values

private theorem timing : requirements.timing := by
  intro cost layout base a b af bf ta tb ea eb same ha hb
  rw [public_trace layout base a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ _ _ run => run.keeps⟩
  intro site member
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem verified : EqualStatement where
  reference := ethlib_reference_result
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.RLPBytes.RISCV64

theorem RISCV64.discv5_rlp_bytes.equal : Discv5.RLPBytes.RISCV64.EqualStatement :=
  Discv5.RLPBytes.RISCV64.verified
