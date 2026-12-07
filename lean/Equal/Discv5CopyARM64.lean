import Proofs.Discv5CopyARM64Concurrency
import Proofs.Discv5CopyARM64Trace
import Proofs.Discv5ZeroARM64Trace

namespace Discv5.Copy.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_byte)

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

theorem Replay.stepsUntil {base link : Addr} {s t : State} {trace : List Observation}
    (run : Replay base link s trace t) :
    StepsUntil (program base) (fun current => current.pc = link) s t := by
  induction run with
  | done => exact .refl _
  | next running before fetched _ ih => exact .step before (.exec running fetched) ih

private theorem native_unique {base link : Addr} {s t u : State} {trace : List Observation}
    (run : Replay base link s trace t) (returned : t.pc = link)
    (other : StepsUntil (program base) (fun st => st.pc = link) s u) (atLink : u.pc = link) :
    u = t := by
  induction run generalizing u with
  | done =>
    cases other with
    | refl => rfl
    | step before _ _ => exact False.elim (before returned)
  | @next current terminal i rest running before fetched tail ih =>
    cases other with
    | refl => exact False.elim (before atLink)
    | step _ transition suffix =>
      have unhooked : (program base).externAt? current.pc = none := rfl
      cases transition with
      | exec _ fetched' =>
        cases Option.some.inj (fetched.symm.trans fetched')
        exact ih returned suffix atLink
      | halt_unmapped _ absent _ => simp [fetched] at absent
      | extern _ hook _ _ => simp [unhooked] at hook
      | extern_fault _ hook _ => simp [unhooked] at hook

private theorem read_byte {m : Memory} {p : Addr} {n i : Nat}
    (grant : m.canRead p n = true) (inside : i < n) :
    m.canRead (p + BitVec.ofNat 64 i) 1 = true := by
  have split : n = i + (1 + (n - i - 1)) := by omega
  rw [split, canRead_split (p := i)] at grant
  have tail := (Bool.and_eq_true_iff.mp grant).2
  rw [canRead_split (p := 1)] at tail
  exact (Bool.and_eq_true_iff.mp tail).1

private theorem canonical {s : State} (entry : Entry s) :
    ∃ t, Completed s t (callTrace s.pc (destination s) (source s) (size s)) ∧ kept t = kept s ∧
      t.mem = s.mem.writeBytes (destination s) (readBytes s.mem (source s) (size s)) ∧
      destination t = destination s + BitVec.ofNat 64 (size s) := by
  obtain ⟨t, run, pc, frame, mem, pointer⟩ := wholeCall entry.cursor rfl
  exact ⟨t, ⟨run, pc, (kept_status frame).trans entry.cursor.live.running⟩, frame, mem, pointer⟩

private theorem actual {s t : State} {trace : List Observation} (entry : Entry s) (run : Completed s t trace) :
    trace = callTrace s.pc (destination s) (source s) (size s) ∧ kept t = kept s ∧
      t.mem = s.mem.writeBytes (destination s) (readBytes s.mem (source s) (size s)) ∧
      destination t = destination s + BitVec.ofNat 64 (size s) := by
  obtain ⟨t', expected, facts⟩ := canonical entry
  obtain ⟨rfl, trace⟩ := replay_unique run.1 run.2.1 expected.1 expected.2.1
  exact ⟨trace, facts⟩

private theorem granted {s : State} (entry : Entry s) {event : Observation}
    (seen : event ∈ callTrace s.pc (destination s) (source s) (size s)) : Granted s event := by
  obtain ⟨site, reads, writes⟩ := callFacts seen
  refine ⟨site.instruction_mem, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨site.code_byte hi, ?_⟩
    obtain ⟨k, pc, _⟩ := site
    rw [pc]
    exact allPerm_byte (entry.cursor.live.image k).2.1 hi
  · intro a w h i hi
    have inside := reads a w h i hi
    refine ⟨inside, ?_⟩
    obtain ⟨j, hj, atOffset⟩ := inside
    rw [atOffset]
    exact read_byte entry.cursor.readable hj
  · intro a w h i hi
    have inside := writes a w h i hi
    refine ⟨inside, ?_⟩
    obtain ⟨j, hj, atOffset⟩ := inside
    rw [atOffset]
    exact allPerm_byte entry.cursor.writable hj

private theorem peer_disjoint {s : State} {p : Addr} (outside : PeerAddress s p)
    {event : Observation} (site : AtSite s.pc event) (reads : Fits (source s) (size s) event.read)
    (writes : Fits (destination s) (size s) event.write) :
    PeerDisjoint p event :=
  ⟨fun i hi eq => outside.1 (eq ▸ site.code_byte (i := i) hi),
    fun a w h i hi eq => outside.2.1 (eq ▸ reads a w h i hi),
    fun a w h i hi eq => outside.2.2 (eq ▸ writes a w h i hi)⟩

private theorem same_trace {a b af bf : State} {ta tb : List Observation}
    (ea : Entry a) (eb : Entry b) (same : PublicEq a b) (ra : Completed a af ta) (rb : Completed b bf tb) :
    ta = tb := by
  rw [(actual ea ra).1, (actual eb rb).1, same.pc, same.dst, same.src, same.length]

private theorem copied {s t : State} {trace : List Observation} (entry : Entry s) (run : Completed s t trace) :
    readBytes t.mem (destination s) (size s) = readBytes s.mem (source s) (size s) := by
  obtain ⟨_, _, memory, _⟩ := actual entry run
  rw [memory]
  let bytes := readBytes s.mem (source s) (size s)
  have len : bytes.length = size s := readBytes_length _ _ _
  have valid : bytes.length ≤ 2 ^ 64 := len.symm ▸ Nat.le_of_lt (s.readReg64 .x2).isLt
  exact (congrArg (readBytes (s.mem.writeBytes (destination s) bytes) (destination s)) len.symm).trans
    (read_written _ _ _ valid)

theorem baseline : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ entry run => ⟨(actual entry run).2.2.2, copied entry run⟩
  abi := fun _ _ _ entry run => ⟨run.2.1, (actual entry run).2.1⟩
  memorySafety := by
    intro s t trace entry run
    obtain ⟨observed, _, memory, _⟩ := actual entry run
    rw [observed, memory]
    refine ⟨fun _ => granted entry, ?_, fun a => writeBytes_perm _ _ a _⟩
    intro a outside
    apply writeBytes_outside
    simpa only [readBytes_length] using outside
  termination := by
    intro s entry
    obtain ⟨t, run, _⟩ := canonical entry
    refine ⟨t, _, run, run.1.stepsUntil, callTrace_length _ _ _ _, ?_, ?_, ?_⟩
    · rw [callTrace_length]
      have h : 8 * (size s / 8) + size s % 8 = size s := by omega
      omega
    · intro other events alternate
      exact replay_unique alternate.1 alternate.2.1 run.1 run.2.1
    · intro other native returned
      exact native_unique run.1 run.2.1 native returned
  concurrency := by
    intro s t trace entry run p byte outside mid head tail _ rest pieces
    apply replay_patch byte rest
    intro event seen
    have inCall : event ∈ callTrace s.pc (destination s) (source s) (size s) :=
      (actual entry run).1 ▸ pieces.symm ▸ List.mem_append_right head seen
    obtain ⟨site, reads, writes⟩ := callFacts inCall
    exact ⟨site.instruction_mem, peer_disjoint outside site reads writes⟩
  publicTrace := fun _ _ _ _ _ _ ea eb same ra rb =>
    ⟨same_trace ea eb same ra rb, ra.2.1.trans (same.ret.trans rb.2.1.symm)⟩
  disclosure := fun _ _ _ _ _ _ ea eb _ bytes ra rb =>
    (copied ea ra).trans (bytes.trans (copied eb rb).symm)
  timing := fun cost _ _ _ _ _ _ ea eb same ra rb =>
    congrArg (time cost) (same_trace ea eb same ra rb)
  effects := by
    intro s t trace entry run
    obtain ⟨observed, frame, _⟩ := actual entry run
    rw [observed]
    exact ⟨frame, fun _ seen => (callFacts seen).1.instruction_mem⟩

end Discv5.Copy.ARM64

theorem ARM64.discv5_copy.equal : Discv5.Baseline.Equal Discv5.Copy.ARM64.requirements :=
  Discv5.Copy.ARM64.baseline
