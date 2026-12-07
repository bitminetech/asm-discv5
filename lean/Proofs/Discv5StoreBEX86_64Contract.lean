import Proofs.Discv5StoreBEX86_64Replay

namespace Discv5.StoreBE.X86_64
open X86

theorem observe_fetch (s : Cpu) (i : Instr) : (observe s i).fetch = s.rip := by
  unfold observe
  split <;> rfl

theorem retires_first_unique {base : Val} {s t u : Cpu} {left right : List Observation} {dest : Val}
    (a : Retires base left s t) (b : Retires base right s u)
    (endA : t.rip = dest) (endB : u.rip = dest)
    (preA : ∀ e ∈ left, e.fetch ≠ dest) (preB : ∀ e ∈ right, e.fetch ≠ dest) :
    t = u ∧ left = right := by
  induction a generalizing right u with
  | stop =>
    cases b with
    | stop => exact ⟨rfl, rfl⟩
    | next _ _ tail => exact False.elim ((preB _ List.mem_cons_self) ((observe_fetch _ _).trans endA))
  | next _ decodeA _ ih =>
    cases b with
    | stop => exact False.elim ((preA _ List.mem_cons_self) ((observe_fetch _ _).trans endB))
    | next _ decodeB tail =>
      have same := Option.some.inj (decodeA.symm.trans decodeB)
      cases same
      obtain ⟨endEq, traceEq⟩ := ih tail endA endB
        (fun e h => preA e (List.mem_cons_of_mem _ h))
        (fun e h => preB e (List.mem_cons_of_mem _ h))
      exact ⟨endEq, congrArg (fun rest => _ :: rest) traceEq⟩

theorem trace_fetches {base pointer stack : Val} {n : Nat} {e : Observation}
    (site : e ∈ publicTrace base stack n pointer) :
    ∃ i, 0 < e.width ∧ i + e.width ≤ 31 ∧ e.fetch = base + BitVec.ofNat 64 i := by
  have loop (p : Val) (k : Nat) (o : Observation) (member : o ∈ loopTrace base stack k p) :
      ∃ i, 0 < o.width ∧ i + o.width ≤ 31 ∧ o.fetch = base + BitVec.ofNat 64 i := by
    induction k generalizing p with
    | zero =>
      simp [loopTrace, exitTrace] at member
      rcases member with rfl | rfl | rfl
      · exact ⟨8, by simp [neutral], by simp [neutral], rfl⟩
      · exact ⟨11, by simp [neutral], by simp [neutral], rfl⟩
      · exact ⟨30, by simp, by simp, rfl⟩
    | succ k ih =>
      rw [loopTrace, List.mem_append] at member
      rcases member with round | rest
      · simp [roundTrace] at round
        rcases round with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨11, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨13, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨17, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨20, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨23, by simp, by simp, rfl⟩
        · exact ⟨25, by simp [neutral], by simp [neutral], rfl⟩
        · exact ⟨28, by simp [neutral], by simp [neutral], rfl⟩
      · exact ih _ rest
  simp only [publicTrace, List.mem_cons] at site
  rcases site with rfl | tail
  · exact ⟨0, by simp [neutral], by simp [neutral], rfl⟩
  · exact loop _ _ _ tail

theorem trace_writes (base stack pointer : Val) (n : Nat) :
    (publicTrace base stack n pointer).filterMap Observation.write =
      (List.range n).map (fun i => pointer + BitVec.ofNat 64 i) := by
  have loop (p : Val) (k : Nat) :
      (loopTrace base stack k p).filterMap Observation.write =
        (List.range k).map (fun i => p + BitVec.ofNat 64 i) := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      simp [loopTrace, roundTrace, neutral, ih, List.range_succ_eq_map, List.map_map, Function.comp_def,
        BitVec.ofNat_add, BitVec.add_assoc]
      intro i _
      exact BitVec.add_comm _ _
  exact loop pointer n

theorem trace_reads (base stack pointer : Val) (n : Nat) :
    (publicTrace base stack n pointer).filterMap Observation.read = [(stack, 8)] := by
  have loop (p : Val) (k : Nat) :
      (loopTrace base stack k p).filterMap Observation.read = [(stack, 8)] := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => simp [loopTrace, roundTrace, neutral, ih]
  exact loop pointer n

theorem trace_leaf (base stack pointer : Val) (n : Nat) :
    ∀ o ∈ publicTrace base stack n pointer, o.leaf = true := by
  have loop (p : Val) (k : Nat) : ∀ o ∈ loopTrace base stack k p, o.leaf = true := by
    induction k generalizing p with
    | zero => simp [loopTrace, exitTrace, neutral]
    | succ k ih =>
      simp [loopTrace, roundTrace, neutral]
      exact ih _
  simp [publicTrace, neutral]
  exact loop _ _

private theorem nextOffset (p : Val) (i : Nat) :
    p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem writeBytes_get (m : Mem) (p : Val) (bytes : List (BitVec 8)) (i : Nat)
    (valid : i < bytes.length) (bound : bytes.length ≤ 8) :
    (writeBytes m p bytes).read (p + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing m p i with
  | nil => simp at valid
  | cons b rest ih =>
    cases i with
    | zero =>
      have outside (j : Nat) (small : j < rest.length) : p ≠ p + 1#64 + BitVec.ofNat 64 j := by
        rw [nextOffset]
        intro eq
        have z : 0#64 = BitVec.ofNat 64 (1 + j) :=
          (BitVec.add_right_inj p).mp (by simpa only [BitVec.add_zero] using eq)
        have asNat := congrArg BitVec.toNat z
        have fit : 1 + j < 2 ^ 64 := by simp at bound; omega
        simp [Nat.mod_eq_of_lt fit] at asNat
        omega
      have hold := writeBytes_frame (m.write p b) (p + 1#64) p rest outside
      simp only [writeBytes, BitVec.add_zero, List.getElem_cons_zero, hold, Mem.read_write_same]
    | succ i =>
      have inside : i < rest.length := by simp at valid; omega
      change (writeBytes (m.write p b) (p + 1#64) rest).read (p + BitVec.ofNat 64 (i+1)) = rest[i]'inside
      rw [Nat.add_comm i 1, ← nextOffset]
      exact ih _ _ _ (by simp at valid; omega) (by simp at bound; omega)

theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem readEq_writeBytes {m m' : Mem} (same : ReadEq m m') (p : Val) (bytes : List (BitVec 8)) :
    ReadEq (writeBytes m p bytes) (writeBytes m' p bytes) := by
  induction bytes generalizing m m' p with
  | nil => exact same
  | cons b rest ih => exact ih (readEq_patch same _ _) _

private theorem mem_write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem writeBytes_commute (m : Mem) (p a : Val) (bytes : List (BitVec 8)) (b : BitVec 8)
    (apart : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (writeBytes (m.write a b) p bytes) ((writeBytes m p bytes).write a b) := by
  induction bytes generalizing m p with
  | nil => intro _; rfl
  | cons head tail ih =>
    have first : a ≠ p := by simpa using apart 0 (by simp)
    have rest (i : Nat) (small : i < tail.length) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [nextOffset]
      exact apart (1 + i) (by simp; omega)
    intro q
    exact (readEq_writeBytes (mem_write_commute m a p b head first) _ _ q).trans (ih _ _ rest q)

end Discv5.StoreBE.X86_64
