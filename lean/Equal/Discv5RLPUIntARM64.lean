import Proofs.Discv5RLPUIntEthLib
import Requirements.Discv5RLPUIntARM64
import Proofs.Discv5RLPUIntARM64
import Proofs.Discv5StoreBEARM64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.ARM64

open Arm64 Discv5.Baseline

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private theorem width_site {base : Address} {ev : Access} {n : Nat} {p : Address} {v : BitVec 64}
    (seen : ev ∈ loopTrace base p v n) :
    ∃ index : Fin 21, ev.pc = base + BitVec.ofNat 64 (4 * index.val) := by
  induction n generalizing p with
  | zero =>
    simp only [loopTrace, noWrite, List.map_cons, List.map_nil, List.mem_singleton] at seen
    subst ev
    exact ⟨20, rfl⟩
  | succ n ih =>
    simp only [loopTrace, noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rest
    · exact ⟨16, rfl⟩
    · exact ⟨17, rfl⟩
    · exact ⟨18, rfl⟩
    · exact ⟨19, rfl⟩
    · exact ih rest

private theorem fetch_site {s : State} {ev : Access} (seen : ev ∈ callTrace s) :
    ∃ index : Fin 21, ev.pc = s.pc + BitVec.ofNat 64 (4 * index.val) := by
  dsimp only [callTrace] at seen
  split at seen
  · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · split at seen
    · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
    · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨11, rfl⟩
      · exact ⟨12, rfl⟩
      · exact ⟨13, rfl⟩
      · exact ⟨14, rfl⟩
      · exact ⟨15, rfl⟩
      · exact width_site tail

private theorem loop_write {base p addr : Address} {v : BitVec 64} {n : Nat} {ev : Access} {byte : BitVec 8}
    (seen : ev ∈ loopTrace base p v n) (write : ev.write = some (addr, byte)) :
    ∃ i < n, addr = p + BitVec.ofNat 64 i := by
  induction n generalizing p with
  | zero =>
    simp only [loopTrace, noWrite, List.map_cons, List.map_nil, List.mem_singleton] at seen
    subst ev
    contradiction
  | succ n ih =>
    simp only [loopTrace, noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | tail
    · contradiction
    · contradiction
    · obtain ⟨ha, _⟩ := Prod.mk.inj (Option.some.inj write)
      exact ⟨0, by omega, by simpa using ha.symm⟩
    · contradiction
    · obtain ⟨i, hi, eq⟩ := ih tail
      exact ⟨1 + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem call_write {s : State} {ev : Access} {addr : Address} {byte : BitVec 8}
    (seen : ev ∈ callTrace s) (write : ev.write = some (addr, byte)) :
    ∃ i < (output s).size, addr = (output s).base + BitVec.ofNat 64 i := by
  have nonempty : 0 < (output s).size := by change 0 < (reference (length s)).length; simp [reference]
  have head (h : (output s).base = addr) :
      ∃ i < (output s).size, addr = (output s).base + BitVec.ofNat 64 i :=
    ⟨0, nonempty, by simpa using h.symm⟩
  dsimp only [callTrace] at seen
  split at seen
  · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> try contradiction
    exact head (Prod.mk.inj (Option.some.inj write)).1
  · split at seen
    · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl <;> try contradiction
      exact head (Prod.mk.inj (Option.some.inj write)).1
    · simp only [noWrite, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail <;>
        try contradiction
      · exact head (Prod.mk.inj (Option.some.inj write)).1
      · obtain ⟨i, hi, eq⟩ := loop_write tail write
        have size : (output s).size = lengthBytes (length s) + 1 := by
          change (reference (length s)).length = _
          rw [reference_length, if_neg ‹_›]
        exact ⟨1 + i, by omega, by simpa only [output, BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem call_granted {s : State} (entry : Entry s) {ev : Access} (seen : ev ∈ callTrace s) :
    Granted s ev := by
  obtain ⟨index, wherePC⟩ := fetch_site seen
  refine ⟨?_, wherePC ▸ (entry.loaded index).2.1, ?_⟩
  · intro j hj
    rw [wherePC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact in_region (r := code s) entry.codeExtent (4 * index.val + j) (by change _ < 84; omega)
  · intro addr byte written
    obtain ⟨i, hi, rfl⟩ := call_write seen written
    exact ⟨in_region entry.outputExtent i hi, entry.writable i hi⟩

private theorem retires_memory {base : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) : t.mem = trace.foldl applyWrite s.mem := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ _ memory _ ih => simp only [List.foldl_cons, ih, memory]

private theorem loop_memory (m : Memory) (base p : Address) (v : BitVec 64) (n : Nat) :
    (loopTrace base p v n).foldl applyWrite m = m.writeBytes p (Discv5.StoreBE.encode v n) := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, noWrite, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, applyWrite, Discv5.StoreBE.encode, Memory.writeBytes]
    exact ih _ _

private theorem call_memory (s : State) :
    (callTrace s).foldl applyWrite s.mem = s.mem.writeBytes (output s).base (result s) := by
  by_cases short : (length s).toNat < 128 <;> by_cases zero : length s = 0#64
  all_goals simp [callTrace, noWrite, short, zero, applyWrite, output, result, reference, payload,
    Memory.writeBytes, loop_memory] at *

private theorem call_length (s : State) : (callTrace s).length ≤ 45 := by
  have loopSize (base p : Address) (v : BitVec 64) (n : Nat) :
      (loopTrace base p v n).length = 4 * n + 1 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace, noWrite, ih]; omega
  have maxCount := lengthBytes_bound (length s)
  by_cases h : (length s).toNat < 128 <;> by_cases zero : length s = 0#64 <;>
    simp [callTrace, noWrite, h, zero, loopSize] <;> omega

private theorem replay_unique {base stop : Address} {s a b : State} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.pc = stop) (br : b.pc = stop)
    (ax : ∀ ev ∈ xs, ev.pc ≠ stop) (bx : ∀ ev ∈ ys, ev.pc ≠ stop) : a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (bx _ List.mem_cons_self ar)
  | next i live fetch member step frame memory rest ih =>
    cases right with
    | done => exact False.elim (ax _ List.mem_cons_self br)
    | next j _ fetch' _ step' _ _ rest' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases step.symm.trans step'
      obtain ⟨rfl,rfl⟩ := ih rest' ar br
        (fun e h => ax e (List.mem_cons_of_mem _ h)) (fun e h => bx e (List.mem_cons_of_mem _ h))
      exact ⟨rfl,rfl⟩

private theorem first_return {base stop : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) (inside : ∀ ev ∈ trace, ev.pc ≠ stop) :
    StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next inst live fetch _ step _ _ tail ih =>
    refine .step (inside _ List.mem_cons_self) ?_ (ih (fun ev h => inside ev (List.mem_cons_of_mem _ h)))
    rw [← step]
    exact .exec live fetch

private theorem noHooks (base addr : Address) : (program base).externAt? addr = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (left : Step (program base) s a) (right : Step (program base) s b) : a = b := by
  cases left <;> cases right <;> simp_all [noHooks]

private theorem first_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b) (ar : a.pc = stop) (br : b.pc = stop) :
    a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

private theorem completed {s : State} (entry : Entry s) :
    ∃ t, Completed s t (callTrace s) ∧ t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (result s).length := by
  obtain ⟨t, run, ret, ptr⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, ptr⟩
  intro ev seen eq
  have inside : (code s).Contains ev.pc := by simpa using (call_granted entry seen).1 0 (by decide)
  exact entry.linkOutside (eq ▸ inside)

private theorem replay_facts {s t : State} {trace : List Access} (entry : Entry s)
    (run : Completed s t trace) :
    trace = callTrace s ∧ t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (result s).length := by
  obtain ⟨_, expected, value⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := replay_unique run.1 expected.1 run.2.1 expected.2.1 run.2.2 expected.2.2
  exact ⟨rfl,value⟩


private theorem writeBytes_outside (m : Memory) (p a : Address) (bytes : List (BitVec 8))
    (outside : ∀ i < bytes.length, a ≠ p + BitVec.ofNat 64 i) :
    (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons byte tail ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have rest (i : Nat) (hi : i < tail.length) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using outside (1 + i) (by simp; omega)
    rw [Memory.writeBytes, ih _ _ rest]
    simp [Memory.write8, head]

private theorem writeBytes_reads (m : Memory) (p : Address) (bytes : List (BitVec 8))
    (bound : bytes.length ≤ 9) : (m.writeBytes p bytes).readBytes p bytes.length = bytes := by
  cases bytes with
  | nil => rfl
  | cons first rest =>
    have apart (i : Nat) (inside : i < rest.length) : p ≠ p + 1#64 + BitVec.ofNat 64 i := by
      intro eq
      have offset : 0#64 = BitVec.ofNat 64 (1 + i) :=
        (BitVec.add_right_inj p).mp (by simpa only [BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using eq)
      have num := congrArg BitVec.toNat offset
      have range : 1 + i < 2^64 := by simp at bound; omega
      simp [Nat.mod_eq_of_lt range] at num
      omega
    have cell := writeBytes_outside (m.write8 p first) (p + 1#64) p rest apart
    have head : ((m.write8 p first).writeBytes (p + 1#64) rest).read8 p = first := by
      unfold Memory.read8
      rw [cell]
      simp [Memory.write8]
    simp only [Memory.writeBytes, List.length_cons, Memory.readBytes, head, List.cons.injEq, true_and]
    exact Discv5.StoreBE.ARM64.writeBytes_read _ _ _ (by simp at bound; omega)

private theorem same_result {a b : State} (same : SamePublic a b) : result a = result b := by
  simp only [result, same.2.2.1]

private theorem same_trace {a b : State} (same : SamePublic a b) : callTrace a = callTrace b := by
  have p : a.readReg64 .x0 = b.readReg64 .x0 := same.2.1
  simp only [callTrace, same.1, p, same.2.2.1]

private theorem commute_peer {s : State} (entry : Entry s) (m : Memory)
    (writes : List (Address × BitVec 8)) (peer : PeerWrites s writes) :
    (applyWrites m writes).writeBytes (output s).base (result s) =
      applyWrites (m.writeBytes (output s).base (result s)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have apart (i : Nat) (hi : i < (result s).length) : w.1 ≠ (output s).base + BitVec.ofNat 64 i := by
      intro eq
      apply (peer _ List.mem_cons_self).2
      rw [eq]
      exact in_region entry.outputExtent i hi
    have later : PeerWrites s tail := fun z hz => peer z (List.mem_cons_of_mem _ hz)
    change (applyWrites (m.write8 w.1 w.2) tail).writeBytes _ _ =
      applyWrites ((m.writeBytes _ _).write8 w.1 w.2) tail
    rw [ih _ later, Discv5.StoreBE.ARM64.writeBytes_commute_patch _ _ _ _ _ apart]

private theorem permissions {base : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) (addr : Address) : t.mem.perm addr = s.mem.perm addr := by
  induction run with
  | done => rfl
  | next i live fetch member step frame memory tail ih =>
    rw [ih, memory]
    unfold applyWrite
    split
    · rfl
    · exact Discv5.StoreBE.ARM64.write8_perm _ _ _ _

private theorem reference_result :
    ∀ s t trace, Entry s → Completed s t trace →
      t.mem = s.mem.writeBytes (output s).base (result s) ∧
        t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 (result s).length := by
  intro s t trace entry run
  obtain ⟨h, ptr⟩ := replay_facts entry run
  exact ⟨(retires_memory run.1).trans (h.symm ▸ call_memory s), ptr⟩

private theorem abi : requirements.abi := by
  intro s t trace entry run
  have frame := run.1.preserves
  exact ⟨run.2.1, frame.stack, frame.running entry.running, frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro s t trace entry run
  refine ⟨fun _ h => call_granted entry ((replay_facts entry run).1 ▸ h), ?_⟩
  intro addr outside
  rw [(reference_result s t trace entry run).1]
  apply writeBytes_outside
  intro i hi h
  exact outside (h.symm ▸ in_region entry.outputExtent i hi)

private theorem termination : requirements.termination := by
  intro s entry
  obtain ⟨t, run, _⟩ := completed entry
  have steps := first_return run.1 run.2.2
  exact ⟨t, callTrace s, run, call_length s, steps, fun _ other ret => first_unique other steps ret run.2.1⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro s t trace writes entry run peer ev member
    obtain ⟨codeAddr, _, data⟩ := (memory_safety s t trace entry run).1 ev member
    refine ⟨?_, ?_⟩
    · intro j hj w hw eq
      exact (peer w hw).1 (eq ▸ codeAddr j hj)
    · intro addr byte written w hw eq
      exact (peer w hw).2 (eq ▸ (data addr byte written).1)
  · intro s t trace writes entry run peer
    rw [(reference_result s t trace entry run).1]
    exact commute_peer entry s.mem writes peer

private theorem public_trace : requirements.publicTrace := by
  intro a b af bf ta tb ea eb same ha hb
  rw [(replay_facts ea ha).1, (replay_facts eb hb).1, same_trace same]

private theorem disclosure : requirements.disclosure := by
  intro a b af bf ta tb ea eb same ha hb
  obtain ⟨ma, pa⟩ := reference_result a af ta ea ha
  obtain ⟨mb, pb⟩ := reference_result b bf tb eb hb
  have sameBytes := same_result same
  have readA : af.mem.readBytes (output a).base (output a).size = result a := by
    rw [ma]
    exact writeBytes_reads _ _ _ (reference_bound _)
  have readB : bf.mem.readBytes (output b).base (output b).size = result b := by
    rw [mb]
    exact writeBytes_reads _ _ _ (reference_bound _)
  refine ⟨public_trace a b af bf ta tb ea eb same ha hb, ?_, ha.2.1.trans (same.2.2.2.2.trans hb.2.1.symm), ?_⟩
  · rw [pa, pb, same.2.1, sameBytes]
  · rw [readA, readB, sameBytes]

private theorem timing : requirements.timing := by
  intro cost a b af bf ta tb ea eb same ha hb
  rw [public_trace a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ run => ⟨run.preserves, permissions run⟩⟩
  intro i member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem verified : EqualStatement where
  reference := by
    intro s t trace entry run
    dsimp only
    rw [ethlibReference_eq]
    exact reference_result s t trace entry run
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.RLPUInt.ARM64

theorem ARM64.discv5_rlp_uint.equal : Discv5.RLPUInt.ARM64.EqualStatement :=
  Discv5.RLPUInt.ARM64.verified
