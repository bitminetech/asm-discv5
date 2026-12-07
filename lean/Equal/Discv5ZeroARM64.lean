import Proofs.Discv5ZeroARM64Concurrency

namespace Discv5.Zero.ARM64

open Arm64 Discv5.Baseline

private theorem replay_unique {base link : Addr} {s t u : State} {left right : List Observation}
    (a : Replay base link s left t) (ha : t.pc = link)
    (b : Replay base link s right u) (hb : u.pc = link) : t = u ∧ left = right := by
  induction a generalizing u right with
  | done =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | next _ active _ _ => exact False.elim (active ha)
  | next _ active fetch _ ih =>
    cases b with
    | done => exact False.elim (active hb)
    | next _ _ fetch' rest' =>
      have eq := Option.some.inj (fetch.symm.trans fetch')
      cases eq
      obtain ⟨finish, trace⟩ := ih ha rest' hb
      exact ⟨finish, congrArg (List.cons _) trace⟩

private theorem within_region {p a : Addr} {n : Nat} (valid : Region.Valid ⟨p, n⟩) :
    Within p n a ↔ Region.Contains ⟨p, n⟩ a := by
  change p.toNat + n ≤ 2 ^ 64 at valid
  have convert (i : Nat) (hi : i < n) : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show p.toNat + i < 2 ^ 64 by omega)]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change p.toNat ≤ (p + BitVec.ofNat 64 i).toNat ∧ _ < p.toNat + n
    rw [convert i hi]
    omega
  · intro inside
    change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n at inside
    let i := a.toNat - p.toNat
    have hi : i < n := by dsimp [i]; omega
    exact ⟨i, hi, BitVec.eq_of_toNat_eq (by rw [convert i hi]; dsimp [i]; omega)⟩

private theorem canonical {s : State} (entry : Entry s) :
    ∃ t, Completed s t (callTrace s.pc (destination s) (size s)) ∧ kept t = kept s ∧
      t.mem = fill s.mem (destination s) (size s) ∧
      destination t = returnPointer (destination s) (size s) ∧ t.readReg64 .x1 = 0 := by
  obtain ⟨t, run, pc, frame, mem, pointer, counter⟩ := wholeCall entry.cursor rfl
  exact ⟨t, ⟨run, pc, (kept_status frame).trans entry.cursor.live.running⟩,
    frame, mem, pointer, counter⟩

private theorem actual {s t : State} {trace : List Observation} (entry : Entry s) (run : Completed s t trace) :
    trace = callTrace s.pc (destination s) (size s) ∧ kept t = kept s ∧
      t.mem = fill s.mem (destination s) (size s) ∧
      destination t = returnPointer (destination s) (size s) ∧ t.readReg64 .x1 = 0 := by
  obtain ⟨t', replay, facts⟩ := canonical entry
  obtain ⟨rfl, trace⟩ := replay_unique run.1 run.2.1 replay.1 replay.2.1
  exact ⟨trace, facts⟩

private theorem granted {s : State} (entry : Entry s) {event : Observation}
    (seen : event ∈ callTrace s.pc (destination s) (size s)) : Granted s event := by
  obtain ⟨site, fits⟩ := callFacts seen
  refine ⟨site.instruction_mem, ?_, ?_⟩
  · intro i hi
    refine ⟨site.code_byte hi, ?_⟩
    obtain ⟨k, pc, _⟩ := site
    rw [pc]
    exact allPerm_byte (entry.cursor.live.image k).2.1 hi
  · intro a w h i hi
    have inside := fits a w h i hi
    refine ⟨inside, ?_⟩
    obtain ⟨j, hj, atOffset⟩ := inside
    rw [atOffset]
    exact allPerm_byte entry.cursor.writable hj

private theorem peer_disjoint {s : State} {p : Addr} (outside : PeerAddress s p)
    {event : Observation} (site : AtSite s.pc event) (fits : WriteFits (destination s) (size s) event) :
    PeerDisjoint p event :=
  ⟨fun i hi eq => outside.1 (eq ▸ site.code_byte (i := i) hi),
    fun a w h i hi eq => outside.2 (eq ▸ fits a w h i hi)⟩

private theorem same_trace {a b af bf : State} {ta tb : List Observation}
    (ea : Entry a) (eb : Entry b) (same : PublicEq a b) (ra : Completed a af ta) (rb : Completed b bf tb) :
    ta = tb := by
  rw [(actual ea ra).1, (actual eb rb).1, same.1, same.2.1, same.2.2.1]

theorem baseline : Discv5.Baseline.Equal requirements where
  reference := by
    intro s t trace entry run
    obtain ⟨_, _, mem, pointer, _⟩ := actual entry run
    refine ⟨pointer, fun a => ?_⟩
    rw [mem]
    by_cases inside : Within (destination s) (size s) a
    · rw [fill_zero _ _ _ inside]
      exact (if_pos ((within_region entry.outputValid).mp inside)).symm
    · rw [show reference (fun p => s.mem.read8 p) (destination s) (size s) a = s.mem.read8 a from
        if_neg (fun hit => inside ((within_region entry.outputValid).mpr hit))]
      unfold Memory.read8
      rw [fill_outside _ _ _ inside]
  abi := fun s t trace entry run => ⟨run.2.1, (actual entry run).2.1⟩
  memorySafety := by
    intro s t trace entry run
    obtain ⟨observed, _, mem, _, _⟩ := actual entry run
    rw [observed, mem]
    exact ⟨fun event seen => granted entry seen,
      fun a outside => fill_outside _ _ _ outside, fun a => fill_perm _ _ _ _⟩
  termination := by
    intro s entry
    obtain ⟨t, run, _⟩ := canonical entry
    refine ⟨t, _, run, callTrace_length _ _ _, ?_, ?_⟩
    · rw [callTrace_length]
      have h : 8 * (size s / 8) + size s % 8 = size s := by omega
      omega
    · intro other events alternate
      exact replay_unique alternate.1 alternate.2.1 run.1 run.2.1
  concurrency := by
    intro s t trace entry run p byte outside
    have traceEq := (actual entry run).1
    have access (event : Observation) (seen : event ∈ trace) :
        event.instruction ∈ instructions ∧ PeerDisjoint p event := by
      rw [traceEq] at seen
      obtain ⟨site, fits⟩ := callFacts seen
      exact ⟨site.instruction_mem, peer_disjoint outside site fits⟩
    refine ⟨fun event seen => (access event seen).2, ?_⟩
    intro middle head tail first rest
    have joined := (replay_unique (replay_append first rest) run.2.1 run.1 run.2.1).2
    exact replay_patch byte rest (fun event seen => access event (joined ▸ List.mem_append_right _ seen))
  publicTrace := fun _ _ _ _ _ _ ea eb same ra rb => same_trace ea eb same ra rb
  disclosure := by
    intro a b af bf ta tb ea eb same ra rb
    obtain ⟨_, _, am, ar, ac⟩ := actual ea ra
    obtain ⟨_, _, bm, br, bc⟩ := actual eb rb
    refine ⟨by rw [ar, br, same.2.1, same.2.2.1], ac.trans bc.symm, ?_⟩
    intro p inside
    rw [am, bm, fill_zero _ _ _ inside, fill_zero]
    rwa [← same.2.1, ← same.2.2.1]
  timing := by
    intro cost a b af bf ta tb ea eb same ra rb
    rw [same_trace ea eb same ra rb]
  effects := by
    intro s t trace entry run
    obtain ⟨observed, frame, _⟩ := actual entry run
    rw [observed]
    exact ⟨frame, fun _ seen => (callFacts seen).1.instruction_mem⟩

end Discv5.Zero.ARM64

theorem ARM64.discv5_zero.equal : Discv5.Baseline.Equal Discv5.Zero.ARM64.requirements :=
  Discv5.Zero.ARM64.baseline
