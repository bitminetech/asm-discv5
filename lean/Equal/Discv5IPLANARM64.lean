import Proofs.Discv5IPLANARM64Contract
import Proofs.Discv5ZeroARM64Trace

namespace Discv5.IPLAN.ARM64

open Arm64 Discv5.Baseline

private theorem contains_offset (region : Region) (valid : region.Valid) {i : Nat} (bound : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + i < 2 ^ 64)]
  omega

private theorem data_valid {s : State} (entry : Entry s) : (input s).Valid := by
  have fits := entry.inputValid
  change (endpoint s).toNat + 32 ≤ 2 ^ 64 at fits
  change ((endpoint s) + 8#64).toNat + 24 ≤ 2 ^ 64
  rw [BitVec.toNat_add]
  change ((endpoint s).toNat + 8) % 2 ^ 64 + 24 ≤ 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : (endpoint s).toNat + 8 < 2 ^ 64)]
  omega

private theorem live {s : State} (entry : Entry s) : Live s.pc (link s) s := by
  refine ⟨entry.loaded, entry.running, fun i eq => ?_⟩
  have inside := contains_offset (code s) entry.codeValid (i := 4 * i.val)
    (show 4 * i.val < 212 by have h := i.isLt; omega)
  exact entry.returnOutside (eq ▸ inside)

structure Facts (s t : State) (trace : List Observation) : Prop where
  segment : Segment s.pc (link s) s t trace (plan (family s) (address s)).slots
  completed : Completed s t trace
  result : t.readReg64 .x0 = Discv5.IPLAN.reference (family s) (address s)
  bound : trace.length ≤ 33
  reads : TraceReads trace (endpointLoans (endpoint s))
  readOrder : trace.filterMap Observation.read = publicReads (endpoint s) (family s) (address s)

private theorem canonical {s : State} (entry : Entry s) : ∃ t trace, Facts s t trace := by
  obtain ⟨t, trace, segment, returned, value, bound, read, order⟩ :=
    full_body (live entry) rfl entry.readable rfl
  exact ⟨t, trace, ⟨segment, ⟨segment.replay, returned, (congrArg State.status segment.keep).trans entry.running⟩,
    value.trans (branches_reference _ _), bound, read, order⟩⟩

private theorem actual {s t : State} {trace : List Observation} (entry : Entry s)
    (run : Completed s t trace) : Facts s t trace := by
  obtain ⟨expected, seen, checked⟩ := canonical entry
  obtain ⟨rfl, rfl⟩ := replay_unique run.1 run.2.1 checked.completed.1 checked.completed.2.1
  exact checked

private theorem loan_offset {base a : Addr} {width : Nat} (member : (a, width) ∈ endpointLoans base) :
    ∃ offset : Nat, a = (base + 8#64) + BitVec.ofNat 64 offset ∧ offset + width ≤ 24 := by
  simp only [endpointLoans, v6Loans, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;> cases h
  · exact ⟨0, by simp, by decide⟩
  · exact ⟨8, by rw [BitVec.add_assoc]; rfl, by decide⟩
  · exact ⟨16, by simp [BitVec.add_assoc], by decide⟩
  · exact ⟨8, by rw [BitVec.add_assoc]; rfl, by decide⟩
  · exact ⟨9, by simp [BitVec.add_assoc], by decide⟩
  · exact ⟨20, by simp [BitVec.add_assoc], by decide⟩
  · exact ⟨21, by simp [BitVec.add_assoc], by decide⟩

private theorem granted {s t : State} {trace : List Observation} (entry : Entry s)
    (checked : Facts s t trace) (event : Observation) (seen : event ∈ trace) : Granted s event := by
  have site := checked.segment.sites _ seen
  refine ⟨site.member, ?_, ?_⟩
  · intro i hi
    obtain ⟨slot, located, _⟩ := site
    rw [located]
    have bound : 4 * slot.val + i < 212 := by have q := slot.isLt; omega
    have within := contains_offset (code s) entry.codeValid (i := 4 * slot.val + i) bound
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
    exact ⟨within, Discv5.Zero.ARM64.allPerm_byte (entry.loaded slot).2.1 hi⟩
  · intro a w access
    obtain ⟨offset, located, bound⟩ := loan_offset (checked.reads event seen a w access)
    refine ⟨fun i hi => ?_, checked.segment.readable _ seen _ _ access⟩
    rw [located, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact contains_offset (input s) (data_valid entry) (show offset + i < (input s).size by
      change offset + i < 24
      omega)

private theorem equivalent_address {a b : State} (pub : PublicEq a b) : address a = address b := by
  cases h : address a with
  | mk lo hi =>
    cases k : address b with
    | mk lo' hi' =>
      have first := pub.lowerBytes
      have last := pub.upperBytes
      rw [h, k] at first last
      cases first
      cases last
      rfl

private theorem traces_agree {a b af bf : State} {left right : List Observation}
    (pub : PublicEq a b) (aRun : Facts a af left) (bRun : Facts b bf right) : left = right := by
  have data := equivalent_address pub
  have bSites : ∀ e ∈ right, AtSite a.pc e := pub.pc.symm ▸ bRun.segment.sites
  apply records_eq aRun.segment.sites bSites aRun.segment.replay.read_shape bRun.segment.replay.read_shape
  · rw [aRun.segment.pcs, bRun.segment.pcs, pub.pc, pub.family, data]
  · rw [aRun.readOrder, bRun.readOrder, pub.endpoint, pub.family, data]

theorem baseline : Equal requirements where
  reference := fun _ _ _ entry call => (actual entry call).result
  abi := fun _ _ _ entry call => ⟨call.2.1, (actual entry call).segment.keep⟩
  memorySafety := by
    intro s t trace entry call
    have checked := actual entry call
    have memory : (kept t).mem = (kept s).mem := congrArg State.mem checked.segment.keep
    exact ⟨granted entry checked, memory⟩
  termination := by
    intro s entry
    obtain ⟨t, trace, checked⟩ := canonical entry
    exact ⟨t, trace, checked.completed, checked.bound, replay_native checked.segment.replay,
      fun _ _ run => replay_unique run.1 run.2.1 checked.completed.1 checked.completed.2.1,
      fun _ run returned => native_first_unique checked.completed.1 checked.completed.2.1 run returned⟩
  concurrency := by
    intro s t trace entry call peer byte noCode noInput mid head tail first remaining pieces
    have checked := actual entry call
    have knownHead (e : Observation) (h : e ∈ head) : Granted s e :=
      granted entry checked e (pieces.symm ▸ List.mem_append_left tail h)
    have knownTail (e : Observation) (h : e ∈ tail) : Granted s e :=
      granted entry checked e (pieces.symm ▸ List.mem_append_right head h)
    have memEq := congrArg State.mem (first.keeps (fun e h => (knownHead e h).1)
      (fun e h a w r => (knownHead e h).2.2 a w r |>.2))
    change mid.mem = s.mem at memEq
    apply replay_patch byte remaining (fun e h => (knownTail e h).1)
    · intro e seen i hi eq
      exact noCode (eq ▸ (knownTail e seen).2.1 i hi |>.1)
    · intro e seen a w read i hi eq
      exact noInput (eq ▸ ((knownTail e seen).2.2 a w read).1 i hi)
    · intro e seen a w read
      rw [memEq]
      exact (knownTail e seen).2.2 a w read |>.2
  publicTrace := fun _ _ _ _ _ _ ea eb same left right =>
    ⟨traces_agree same (actual ea left) (actual eb right),
      left.2.1.trans (same.link.trans right.2.1.symm)⟩
  disclosure := by
    intro a b af bf ta tb ea eb same left right
    rw [(actual ea left).result, (actual eb right).result, same.family, equivalent_address same]
  timing := fun charge _ _ _ _ _ _ ea eb same left right =>
    congrArg (time charge) (traces_agree same (actual ea left) (actual eb right))
  effects := by
    intro s t trace entry call
    have segment := (actual entry call).segment
    exact ⟨segment.keep, fun e seen => (segment.sites e seen).member⟩

end Discv5.IPLAN.ARM64

theorem ARM64.discv5_ip_lan.equal : Discv5.Baseline.Equal Discv5.IPLAN.ARM64.requirements :=
  Discv5.IPLAN.ARM64.baseline
