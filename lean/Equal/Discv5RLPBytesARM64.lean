import Proofs.Discv5RLPBytesEthLib
import Requirements.Discv5RLPBytesARM64
import Proofs.Discv5RLPBytesARM64
import Proofs.Discv5StoreBEARM64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.RLPBytes.ARM64

open Arm64 Discv5.Baseline

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private def Fits (base source target : Address) (nr nw : Nat) (event : Access) : Prop :=
  (∃ offset, event.pc = base + BitVec.ofNat 64 offset ∧ offset % 4 = 0 ∧ offset + 4 ≤ 128) ∧
    (∀ a, event.read = some a → ∃ j < nr, a = source + BitVec.ofNat 64 j) ∧
    (∀ a b, event.write = some (a,b) → ∃ j < nw, a = target + BitVec.ofNat 64 j)

private theorem fits_plain (base src dst : Address) (nr nw off : Nat)
    (aligned : off % 4 = 0) (fit : off + 4 ≤ 128) :
    Fits base src dst nr nw (plain base off) :=
  ⟨⟨off, rfl, aligned, fit⟩, by simp [plain], by simp [plain]⟩

private theorem fits_read (base src dst : Address) (nr nw off : Nat)
    (aligned : off % 4 = 0) (fit : off + 4 ≤ 128) (has : 0 < nr) :
    Fits base src dst nr nw (read base off src) := by
  refine ⟨⟨off, rfl, aligned, fit⟩, ?_, by simp [read]⟩
  intro a h
  exact ⟨0, has, by simpa using (Option.some.inj h).symm⟩

private theorem fits_write (base src dst : Address) (nr nw off : Nat) (byte : BitVec 8)
    (aligned : off % 4 = 0) (fit : off + 4 ≤ 128) (has : 0 < nw) :
    Fits base src dst nr nw (write base off dst byte) := by
  refine ⟨⟨off, rfl, aligned, fit⟩, by simp [write], ?_⟩
  intro a b h
  exact ⟨0, has, by simpa using (Prod.mk.inj (Option.some.inj h)).1.symm⟩

private theorem fits_shift {base src dst : Address} {nr nw sr sw totalR totalW : Nat} {event : Access}
    (hit : Fits base (src + BitVec.ofNat 64 sr) (dst + BitVec.ofNat 64 sw) nr nw event)
    (rs : sr + nr ≤ totalR) (ws : sw + nw ≤ totalW) :
    Fits base src dst totalR totalW event := by
  refine ⟨hit.1, ?_, ?_⟩
  · intro a h
    obtain ⟨j, hj, eq⟩ := hit.2.1 a h
    exact ⟨sr + j, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩
  · intro a b h
    obtain ⟨j, hj, eq⟩ := hit.2.2 a b h
    exact ⟨sw + j, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem head_loop {base src dst : Address} {v : BitVec 64} {n nr : Nat} {event : Access}
    (hit : event ∈ loopTrace base dst v n) : Fits base src dst nr n event := by
  induction n generalizing dst with
  | zero => simp [loopTrace] at hit
  | succ n ih =>
    simp only [loopTrace,noWrite,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons] at hit
    rcases hit with rfl | rfl | rfl | rfl | tail
    · exact fits_plain _ _ _ _ _ 88 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 92 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ 96 _ (by decide) (by decide) (by omega)
    · exact fits_plain _ _ _ _ _ 100 (by decide) (by decide)
    · exact fits_shift (sr := 0) (sw := 1) (by simpa using ih tail) (by omega) (by omega)

private theorem copy_loop_fits {base src dst : Address} {bytes : List (BitVec 8)} {event : Access}
    (hit : event ∈ copyTrace base dst src bytes) : Fits base src dst bytes.length bytes.length event := by
  induction bytes generalizing src dst with
  | nil =>
    simp [copyTrace, noWrite] at hit
    rcases hit with rfl | rfl
    · exact fits_plain _ _ _ _ _ 104 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 124 (by decide) (by decide)
  | cons b rest ih =>
    simp only [copyTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | tail
    · exact fits_plain _ _ _ _ _ 104 (by decide) (by decide)
    · exact fits_read _ _ _ _ _ 108 (by decide) (by decide) (by simp)
    · exact fits_write _ _ _ _ _ 112 _ (by decide) (by decide) (by simp)
    · exact fits_plain _ _ _ _ _ 116 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 120 (by decide) (by decide)
    · exact fits_shift (sr := 1) (sw := 1) (ih tail) (by simp; omega) (by simp; omega)

private theorem header_fits {base src dst : Address} {v : BitVec 64} {event : Access} {nr : Nat}
    (hit : event ∈ headerTrace base dst v) : Fits base src dst nr (header v).length event := by
  by_cases small : v.toNat ≤ 55
  · simp only [headerTrace, if_pos small, List.mem_cons, List.not_mem_nil, or_false] at hit
    rw [header_length, if_pos small]
    rcases hit with rfl | rfl | rfl
    · exact fits_plain _ _ _ _ _ 44 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ 48 _ (by decide) (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 52 (by decide) (by decide)
  · simp only [headerTrace, if_neg small, noWrite, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons] at hit
    rw [header_length, if_neg small]
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail
    · exact fits_plain _ _ _ _ _ 56 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 60 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 64 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 68 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 72 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ 76 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ 80 _ (by decide) (by decide) (by omega)
    · exact fits_plain _ _ _ _ _ 84 (by decide) (by decide)
    · exact fits_shift (sr := 0) (sw := 1) (by simpa using head_loop (nr := nr) tail) (by omega) (by omega)

private theorem general_fits {s : State} {event : Access} (h : ¬literal s)
    (hit : event ∈ noWrite s.pc [28,32,36,40] ++ headerTrace s.pc (dst s) (length s) ++
      copyTrace s.pc (dst s + BitVec.ofNat 64 (header (length s)).length) (src s) (dataBytes s)) :
    Fits s.pc (src s) (dst s) (input s).size (output s).size event := by
  have size : (output s).size = (header (length s)).length + (dataBytes s).length := by
    change (result s).length = _
    rw [general_result h, List.length_append]
  rcases List.mem_append.mp hit with inHead | copy
  · rcases List.mem_append.mp inHead with setup | hd
    · simp only [noWrite, List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at setup
      rcases setup with rfl | rfl | rfl | rfl
      · exact fits_plain _ _ _ _ _ 28 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ 32 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ 36 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ 40 (by decide) (by decide)
    · exact fits_shift (sr := 0) (sw := 0) (by simpa using header_fits (nr := (input s).size) hd)
        (by omega) (by omega)
  · exact fits_shift (sr := 0) (sw := (header (length s)).length) (by simpa using copy_loop_fits copy)
      (by change 0 + (dataBytes s).length ≤ (length s).toNat; rw [data_length]; omega) (by omega)

private theorem trace_fits {s : State} {event : Access} (hit : event ∈ callTrace s) :
    Fits s.pc (src s) (dst s) (input s).size (output s).size event := by
  simp only [callTrace,noWrite,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons] at hit
  rcases hit with rfl | rfl | tail
  · exact fits_plain _ _ _ _ _ 0 (by decide) (by decide)
  · exact fits_plain _ _ _ _ _ 4 (by decide) (by decide)
  · by_cases one : length s = 1#64
    · simp only [one, if_true,List.cons_append,List.nil_append,List.mem_cons,true_and] at tail
      rcases tail with rfl | rfl | rfl | rest
      · exact fits_read _ _ _ _ _ 8 (by decide) (by decide) (by change 0 < (length s).toNat; rw [one]; decide)
      · exact fits_plain _ _ _ _ _ 12 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ 16 (by decide) (by decide)
      · by_cases small : (s.mem.read8 (src s)).toNat < 128
        · simp only [if_pos small, List.mem_cons, List.not_mem_nil, or_false] at rest
          have size : (output s).size = 1 := congrArg List.length (literal_result ⟨one, small⟩)
          rcases rest with rfl | rfl
          · exact fits_write _ _ _ _ _ 20 _ (by decide) (by decide) (by omega)
          · exact fits_plain _ _ _ _ _ 24 (by decide) (by decide)
        · have notLit : ¬literal s := fun h => small h.2
          apply general_fits notLit
          simpa [small, one, noWrite, List.append_assoc] using rest
    · have notLit : ¬literal s := fun h => one h.1
      apply general_fits notLit
      simpa [one, noWrite, List.append_assoc] using tail

private theorem call_granted {s : State} (entry : Entry s) {ev : Access} (seen : ev ∈ callTrace s) :
    Granted s ev := by
  obtain ⟨⟨off, pc, align, fit⟩, reads, writes⟩ := trace_fits seen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact in_region (r := code s) entry.codeExtent (off + j) (by change _ < 128; omega)
  · have eq : off = 4 * (off / 4) := by omega
    have i : off / 4 < 32 := by omega
    have grant := (entry.loaded ⟨off / 4, i⟩).2.1
    rw [pc, eq]
    exact grant
  · intro a h
    obtain ⟨j, hj, rfl⟩ := reads a h
    exact ⟨input_address entry j hj, entry.readable j hj⟩
  · intro a b h
    obtain ⟨j, hj, rfl⟩ := writes a b h
    exact ⟨in_region entry.outputExtent j hj, entry.writable j hj⟩

private theorem call_memory (s : State) : (callTrace s).foldl applyWrite s.mem = s.mem.writeBytes (dst s) (result s) := by
  by_cases one : length s = 1#64
  · by_cases small : (s.mem.read8 (src s)).toNat < 128
    · rw [literal_result ⟨one, small⟩]
      simp [callTrace, one, small, noWrite, plain, read, write, applyWrite, Memory.writeBytes]
    · rw [general_result (fun h => small h.2), Discv5.Copy.ARM64.writeBytes_append]
      simp [callTrace, one, small, noWrite, plain, read, applyWrite, header_writes, copy_writes]
  · rw [general_result (fun h => one h.1), Discv5.Copy.ARM64.writeBytes_append]
    simp [callTrace, one, noWrite, plain, read, applyWrite, header_writes, copy_writes]

private theorem call_length (s : State) : (callTrace s).length ≤ 51 + 5 * (length s).toNat := by
  have loopSize (base p : Address) (v : BitVec 64) (n : Nat) :
      (loopTrace base p v n).length = 4 * n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace, noWrite, ih]; omega
  have copySize (base p q : Address) (bytes : List (BitVec 8)) :
      (copyTrace base p q bytes).length = 5 * bytes.length + 2 := by
    induction bytes generalizing p q with
    | nil => rfl
    | cons b rest ih => simp [copyTrace, ih]; omega
  have count : lengthBytes (length s) ≤ 8 := Discv5.RLPHeader.lengthBytes_bound _
  by_cases one : length s = 1#64 <;> by_cases lit : (s.mem.read8 (src s)).toNat < 128 <;>
    by_cases short : (length s).toNat ≤ 55 <;>
    simp [callTrace, one, lit, short, noWrite, loopSize, copySize, data_length, headerTrace] <;> omega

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

private theorem memory_read_eq (m : Memory) (p : Address) (n : Nat) :
    m.readBytes p n = readBytes m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (m.read8 p)) (ih (p + 1#64))

private theorem same_result {a b : State} (same : SamePublic a b) : result a = result b := by
  exact congrArg reference same.2.2.2.2.1

private theorem same_trace {a b : State} (same : SamePublic a b) : callTrace a = callTrace b := by
  have check (one : length a = 1#64) : a.mem.read8 (src a) = b.mem.read8 (src b) := by
    have other : length b = 1#64 := same.2.2.2.1.symm.trans one
    have bytes := same.2.2.2.2.1
    change readBytes a.mem (src a) (length a).toNat = readBytes b.mem (src b) (length b).toNat at bytes
    rw [one, other] at bytes
    exact (List.cons.inj bytes).1
  simp only [callTrace]
  by_cases one : length a = 1#64
  · rw [check one, same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1]
  · have other : length b ≠ 1#64 := fun h => one (same.2.2.2.1.trans h)
    simp only [one, other, if_false, false_and]
    rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1]

private theorem commute_peer {s : State} (entry : Entry s) (m : Memory)
    (writes : List (Address × BitVec 8)) (peer : PeerWrites s writes) :
    (applyWrites m writes).writeBytes (output s).base (result s) =
      applyWrites (m.writeBytes (output s).base (result s)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have apart (i : Nat) (hi : i < (result s).length) : w.1 ≠ (output s).base + BitVec.ofNat 64 i := by
      intro eq
      apply (peer _ List.mem_cons_self).2.1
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
  exact ⟨(retired_memory run.1).trans (h.symm ▸ call_memory s), ptr⟩

private theorem ethlib_reference_result : requirements.reference := by
  intro s t trace entry run
  have fits : (dataBytes s).length < 2^64 := by
    rw [data_length s]
    exact (length s).isLt
  exact ⟨result s, ethlib_equivalent (dataBytes s) fits, reference_result s t trace entry run⟩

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
    obtain ⟨codeAddr, _, source, data⟩ := (memory_safety s t trace entry run).1 ev member
    refine ⟨?_, ?_, ?_⟩
    · intro j hj w hw eq
      exact (peer w hw).1 (eq ▸ codeAddr j hj)
    · intro addr seen w hw eq
      exact (peer w hw).2.2 (eq ▸ (source addr seen).1)
    · intro addr byte written w hw eq
      exact (peer w hw).2.1 (eq ▸ (data addr byte written).1)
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
    rw [ma, memory_read_eq]
    exact Discv5.Copy.ARM64.read_written _ _ _ (by
      have h := ea.outputExtent
      change (dst a).toNat + (result a).length ≤ 2^64 at h
      omega)
  have readB : bf.mem.readBytes (output b).base (output b).size = result b := by
    rw [mb, memory_read_eq]
    exact Discv5.Copy.ARM64.read_written _ _ _ (by
      have h := eb.outputExtent
      change (dst b).toNat + (result b).length ≤ 2^64 at h
      omega)
  refine ⟨public_trace a b af bf ta tb ea eb same ha hb, ?_, ha.2.1.trans (same.2.2.2.2.2.2.trans hb.2.1.symm), ?_⟩
  · rw [pa, pb]
    change dst a + BitVec.ofNat 64 (result a).length = dst b + BitVec.ofNat 64 (result b).length
    rw [same.2.1, sameBytes]
  · rw [readA, readB, sameBytes]

private theorem timing : requirements.timing := by
  intro cost a b af bf ta tb ea eb same ha hb
  rw [public_trace a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ run => ⟨run.preserves, permissions run⟩⟩
  intro i member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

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

end Discv5.RLPBytes.ARM64

theorem ARM64.discv5_rlp_bytes.equal : Discv5.RLPBytes.ARM64.EqualStatement :=
  Discv5.RLPBytes.ARM64.verified
