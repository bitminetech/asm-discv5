import Proofs.Discv5CopyRISCV64Loop

namespace Discv5.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Encoding Site)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_commute)

private theorem sameSite {a b : Site} (aIn : a ∈ sites) (bIn : b ∈ sites)
    (offset : a.offset = b.offset) : a = b := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at aIn bIn
  rcases aIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem siteBound {site : Site} (known : site ∈ sites) : site.offset < 20 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem siteOffset {base : Address} {a b : Site} (aIn : a ∈ sites) (bIn : b ∈ sites)
    (pc : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp pc)
  have fitA : a.offset < 2 ^ 64 := by have h := siteBound aIn; omega
  have fitB : b.offset < 2 ^ 64 := by have h := siteBound bIn; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitA, Nat.mod_eq_of_lt fitB] at same
  exact sameSite aIn bIn same

theorem retires_first_unique {base dest : Address} {s t u : Machine} {left right : List Access}
    (first : Retires base s left t) (other : Retires base s right u)
    (endFirst : t.regs.get? .PC = some dest) (endOther : u.regs.get? .PC = some dest)
    (noFirst : ∀ e ∈ left, e.pc ≠ dest) (noOther : ∀ e ∈ right, e.pc ≠ dest) :
    t = u ∧ left = right := by
  induction first generalizing right u with
  | done =>
    cases other with
    | done => exact ⟨rfl, rfl⟩
    | next site _ pc _ _ _ _ _ =>
      have impossible := Option.some.inj (pc.symm.trans endFirst)
      exact False.elim ((noOther _ List.mem_cons_self) impossible)
  | next site member pc loaded decoded retired kept afterRun ih =>
    cases other with
    | done =>
      have impossible := Option.some.inj (pc.symm.trans endOther)
      exact False.elim ((noFirst _ List.mem_cons_self) impossible)
    | next siteB memberB pcB loadedB decodedB retiredB keptB afterRunB =>
      have same := siteOffset member memberB (Option.some.inj (pc.symm.trans pcB))
      cases same
      have nextEq := retired.symm.trans retiredB
      cases nextEq
      obtain ⟨finishes, events⟩ := ih afterRunB endFirst endOther
        (fun e h => noFirst e (List.mem_cons_of_mem _ h))
        (fun e h => noOther e (List.mem_cons_of_mem _ h))
      exact ⟨finishes, congrArg (fun rest => _ :: rest) events⟩

theorem retires_bounded {base dest : Address} {s t u : Machine} {full trace : List Access}
    (complete : Retires base s full t) (prefixRun : Retires base s trace u)
    (returned : t.regs.get? .PC = some dest)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ dest) :
    trace.length ≤ full.length := by
  induction complete generalizing u trace with
  | done =>
    cases prefixRun with
    | done => exact Nat.le_refl 0
    | next site member pc _ _ _ _ _ =>
      exact False.elim (outside site member (Option.some.inj (pc.symm.trans returned)))
  | next site member pc _ _ retired _ _ ih =>
    cases prefixRun with
    | done => exact Nat.zero_le _
    | next site' member' pc' _ _ retired' _ tail =>
      have same := siteOffset member member' (Option.some.inj (pc.symm.trans pc'))
      cases same
      have states := retired.symm.trans retired'
      cases states
      exact Nat.succ_le_succ (ih tail returned)

private theorem pointer_next (p : Address) (i : Nat) :
    p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem patchRAM_at (m : Machine) (p : Address) (b : BitVec 8) :
    (patchRAM m p b).mem[p.toNat]? = some b := by simp [patchRAM]

theorem patchRAM_outside (m : Machine) (p : Address) (b : BitVec 8) (a : Nat)
    (apart : a ≠ p.toNat) :
    (patchRAM m p b).mem[a]? = m.mem[a]? := by
  unfold patchRAM
  simp [Std.ExtHashMap.getElem?_insert, Ne.symm apart]

theorem outputMemory_frame (layout : Placement) (s : Machine) (p : Address)
    (bytes : List (BitVec 8)) (a : Nat)
    (outside : ∀ i, i < bytes.length → a ≠ (layout.physical (p + BitVec.ofNat 64 i)).toNat) :
    (outputMemory layout s p bytes).mem[a]? = s.mem[a]? := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons b rest ih =>
    have tail (j : Nat) (valid : j < rest.length) :
        a ≠ (layout.physical (p + 1#64 + BitVec.ofNat 64 j)).toNat := by
      rw [pointer_next]
      exact outside (1 + j) (by simp; omega)
    have front : a ≠ (layout.physical p).toNat := by simpa using outside 0 (by simp)
    exact (ih _ _ tail).trans (patchRAM_outside _ _ _ _ front)

theorem outputMemory_get (layout : Placement) (s : Machine) (p : Address)
    (bytes : List (BitVec 8)) (i : Nat) (inside : i < bytes.length)
    (distinct : ∀ j k, j < bytes.length → k < bytes.length → j ≠ k →
      layout.physical (p + BitVec.ofNat 64 j) ≠ layout.physical (p + BitVec.ofNat 64 k)) :
    (outputMemory layout s p bytes).mem[(layout.physical (p + BitVec.ofNat 64 i)).toNat]? =
      some bytes[i] := by
  induction bytes generalizing s p i with
  | nil => simp at inside
  | cons b rest ih =>
    cases i with
    | zero =>
      have apart (j : Nat) (valid : j < rest.length) :
          (layout.physical p).toNat ≠ (layout.physical (p + 1#64 + BitVec.ofNat 64 j)).toNat := by
        rw [pointer_next]
        have h := distinct 0 (1 + j) (by simp) (by simp; omega) (by omega)
        intro eq
        apply h
        simpa using BitVec.eq_of_toNat_eq eq
      have out := outputMemory_frame layout (patchRAM s (layout.physical p) b)
        (p + 1#64) rest (layout.physical p).toNat apart
      simp only [outputMemory, BitVec.add_zero, List.getElem_cons_zero, out, patchRAM_at]
    | succ i =>
      have valid : i < rest.length := by simp at inside; omega
      change (outputMemory layout (patchRAM s (layout.physical p) b) (p + 1#64) rest ).mem[(layout.physical (p + BitVec.ofNat 64 (i + 1))).toNat]? = some (rest.get ⟨i, valid⟩)
      rw [Nat.add_comm i 1, ← pointer_next]
      apply ih _ _ _ valid
      intro j k jValid kValid neq
      rw [pointer_next, pointer_next]
      exact distinct _ _ (by simp; omega) (by simp; omega) (by omega)

theorem outputMemory_commute (layout : Placement) (s : Machine) (p a : Address)
    (bytes : List (BitVec 8)) (b : BitVec 8)
    (apart : ∀ i, i < bytes.length → a ≠ layout.physical (p + BitVec.ofNat 64 i)) :
    outputMemory layout (patchRAM s a b) p bytes = patchRAM (outputMemory layout s p bytes) a b := by
  induction bytes generalizing s p with
  | nil => rfl
  | cons front rest ih =>
    have head : a ≠ layout.physical p := by simpa using apart 0 (by simp)
    have tail (i : Nat) (inBounds : i < rest.length) :
        a ≠ layout.physical (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [pointer_next]
      exact apart (1 + i) (by simp; omega)
    simp only [outputMemory]
    rw [patchRAM_commute _ _ _ _ _ head]
    exact ih _ _ tail

private theorem trace_event {base dst src : Address} {n : Nat} {access : Access}
    (seen : access ∈ publicTrace base n dst src) :
    ∃ i : Fin 8, ∃ p q, access = event base p q i := by
  induction n generalizing dst src with
  | zero =>
    simp [publicTrace, returnTrace] at seen
    rcases seen with rfl | rfl
    · exact ⟨0, 0, 0, rfl⟩
    · exact ⟨7, 0, 0, rfl⟩
  | succ n ih =>
    simp only [publicTrace, List.mem_append] at seen
    rcases seen with head | tail
    · simp [iterationTrace] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, dst, src, rfl⟩
      · exact ⟨1, dst, src, rfl⟩
      · exact ⟨2, dst, src, rfl⟩
      · exact ⟨3, dst, src, rfl⟩
      · exact ⟨4, dst, src, rfl⟩
      · exact ⟨5, dst, src, rfl⟩
      · exact ⟨6, dst, src, rfl⟩
    · exact ih tail

theorem trace_pcs {base dst src : Address} {n : Nat} {access : Access}
    (seen : access ∈ publicTrace base n dst src) :
    ∃ i, i < 20 ∧ access.pc = base + BitVec.ofNat 64 i := by
  obtain ⟨i, p, q, rfl⟩ := trace_event seen
  exact ⟨(siteAt i).offset, siteBound (List.getElem_mem (by exact i.isLt)), rfl⟩

theorem trace_writes (base dst src : Address) (n : Nat) :
    (publicTrace base n dst src).filterMap Access.write =
      (List.range n).map (fun i => dst + BitVec.ofNat 64 i) := by
  induction n generalizing dst src with
  | zero => rfl
  | succ n ih =>
    rw [publicTrace, List.filterMap_append, ih]
    change dst :: (List.range n).map _ = _
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def, BitVec.ofNat_add, BitVec.add_assoc]
    intro i _
    exact BitVec.add_comm _ _

theorem trace_reads (base dst src : Address) (n : Nat) :
    (publicTrace base n dst src).filterMap Access.read =
      (List.range n).map (fun i => src + BitVec.ofNat 64 i) := by
  induction n generalizing dst src with
  | zero => rfl
  | succ n ih =>
    rw [publicTrace, List.filterMap_append, ih]
    change src :: (List.range n).map _ = _
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def, BitVec.ofNat_add, BitVec.add_assoc]
    intro i _
    exact BitVec.add_comm _ _

theorem inputBytes_length (layout : Placement) (s : Machine) (n : Nat) (p : Address) :
    (inputBytes layout s n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [inputBytes, ih]

private theorem granule_geometry (i : Fin 8) :
    let site := siteAt i
    site.offset + 2 ≤ 20 ∧
    (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 20) := by
  have known : siteAt i ∈ sites := List.getElem_mem (by exact i.isLt)
  generalize siteAt i = site at known ⊢
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem trace_fetchSpans {base dst src : Address} {n : Nat} {access : Access}
    (seen : access ∈ publicTrace base n dst src)
    (aligned : base.toNat % 4 = 0) (fit : base.toNat + 20 ≤ 2 ^ 64)
    {g : Address × Nat} (granule : g ∈ access.granules) : Span ⟨base, 20⟩ g.1 g.2 := by
  obtain ⟨i, p, q, eq⟩ := trace_event seen
  let site := siteAt i
  let word := base + BitVec.ofNat 64 site.offset
  have atOffset := code_pc_mod aligned fit (i := site.offset) (by exact siteBound (List.getElem_mem (by exact i.isLt)))
  obtain ⟨halfFits, fullFits⟩ := granule_geometry i
  change site.offset + 2 ≤ 20 at halfFits
  change (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 20) at fullFits
  rw [eq] at granule
  change g ∈ Discv5.LoadBE.RISCV64.granulesAt word site.encoding at granule
  unfold Discv5.LoadBE.RISCV64.granulesAt at granule
  by_cases isWord : is_aligned_vaddr (.Virtaddr word) 4 = true
  · rw [if_pos isWord] at granule
    rcases List.mem_singleton.mp granule with rfl
    apply code_span fit
    apply fullFits
    left
    rw [word_aligned_of_toNat, atOffset] at isWord
    exact of_decide_eq_true isWord
  · rw [if_neg isWord] at granule
    cases operand : site.encoding with
    | compressed half =>
      simp only [operand, List.mem_singleton] at granule
      rcases granule with rfl
      exact code_span fit halfFits
    | base instr =>
      simp only [operand, List.mem_cons, List.not_mem_nil, or_false] at granule
      rcases granule with rfl | rfl
      · exact code_span fit halfFits
      · have fourFit : site.offset + 4 ≤ 20 := fullFits (Or.inr (by rw [operand]; rfl))
        change Span ⟨base, 20⟩ (word + 2#64) 2
        unfold word
        rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
        exact code_span fit (by omega)

theorem patch_keeps_code_physical {layout : Placement} {base peer : Address} {s : Machine}
    (loaded : CodeLoaded layout base s)
    (stable : ∀ i : Fin imageBytes.length, layout.physical (base + BitVec.ofNat 64 i.val) ≠ peer)
    (byte : BitVec 8) :
    CodeLoaded layout base (patchRAM s peer byte) := by
  intro i
  have physical := stable i
  have natDiff : (layout.physical (base + BitVec.ofNat 64 i.val)).toNat ≠ peer.toNat :=
    fun same => physical (BitVec.eq_of_toNat_eq same)
  have expected := loaded i
  unfold virtualMemory patchRAM at *
  change ((s.mem.insert peer.toNat byte)[(layout.physical
    (base + BitVec.ofNat 64 i.val)).toNat]?).getD 0#8 = _
  rw [Std.ExtHashMap.getElem?_insert]
  simpa [natDiff, Ne.symm natDiff] using expected

/-- All primitive mapping grants are stable under a permitted peer memory update. -/
theorem patchBoundary {layout : Placement} {initial : Machine} {code input output : Region}
    (env : LinuxBoundary layout initial code input output) (a : Address) (b : BitVec 8)
    (ordinary : layout.ordinary a) :
    LinuxBoundary layout (patchRAM initial a b) code input output := by
  have restore : Kept initial (patchRAM initial a b) := write_keeps _ _ _
  have metadata : RAMFrame layout.ordinary initial (patchRAM initial a b) := RAMFrame.insert ordinary b
  exact ⟨env.user, fun s h => env.profile s (restore.trans h),
    fun s h frame => env.fetchRAM s (restore.trans h) (metadata.trans frame),
    fun s h frame => env.inputRAM s (restore.trans h) (metadata.trans frame),
    fun s h frame => env.addressUnmasked s (restore.trans h) (metadata.trans frame),
    fun s h frame => env.dataProfile s (restore.trans h) (metadata.trans frame),
    env.readGrant, fun s h frame => env.storeRAM s (restore.trans h) (metadata.trans frame),
    env.execGrant, env.writeGrant, env.codeOrdinary, env.inputOrdinary, env.outputOrdinary,
    env.disjoint, env.buffersDisjoint, env.distinct⟩

private theorem next_unique {base : Address} {s t' u : Machine} {site : Site} {e : Access}
    (member : site ∈ sites) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t')
    (one : Retires base s [e] u) : t' = u := by
  cases one with
  | next chosen member' pc' _ _ retired' _ rest =>
    cases rest with
    | done =>
      have eq := siteOffset member member' (Option.some.inj (pc.symm.trans pc'))
      cases eq
      have state := retired.symm.trans retired'
      cases state
      rfl

/-- Replay starts at the patch of the actual intermediate state, not merely
at a patched call entry. The witness matches every retired observation and
returns the patched terminal machine state. -/
theorem StatePath.patch_suffix {base a : Address} {b : BitVec 8}
    {s middle t : Machine} {before after : List Access} {states : List Machine}
    (originalPrefix : Retires base s before middle)
    (original : StatePath base s (before ++ after) states t)
    (patched : StatePath base (patchRAM s a b) (before ++ after)
      (states.map fun m => patchRAM m a b) (patchRAM t a b)) :
    Retires base (patchRAM middle a b) after (patchRAM t a b) := by
  induction originalPrefix generalizing states with
  | done => exact patched.forget
  | next site member pc fetch decode retired kept rest ih =>
    cases original with
    | more one tail =>
      cases patched with
      | more patchedOne patchedTail =>
        have identical := next_unique member pc retired one
        cases identical
        exact ih tail patchedTail

end Discv5.Copy.RISCV64
