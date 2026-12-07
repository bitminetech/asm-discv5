import Proofs.Discv5StoreBEEthLib
import Requirements.Discv5StoreBEARM64
import Proofs.Discv5StoreBEARM64Concurrency

namespace Discv5.StoreBE.ARM64

open Arm64
open Discv5.Baseline

private theorem region_offset {r : Region} (valid : r.Valid) {i : Nat} (offset : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have regionFit : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  have fit : r.base.toNat + i < 2 ^ 64 := by omega
  have indexFit : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt indexFit, Nat.mod_eq_of_lt fit]
  exact ⟨by omega, by omega⟩

private theorem trace_inside {base : Addr} {s : State} (entry : Entry base s)
    {e : Observation} (site : e ∈ publicTrace base (output s).base (output s).size)
    {byte : Nat} (width : byte < 4) :
    (codeRegion base).Contains (e.fetch + BitVec.ofNat 64 byte) := by
  obtain ⟨index, bound, whereAt⟩ := trace_fetches site
  rw [whereAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset entry.imageFit
  change 4 * index + byte < 28
  omega

private theorem firstTrace {base : Addr} {s : State} (entry : Entry base s) :
    ∀ e ∈ publicTrace base (output s).base (output s).size, e.fetch ≠ s.readReg64 .lr := by
  intro event member eq
  have inside := trace_inside entry member (byte := 0) (by decide)
  simp only [BitVec.add_zero] at inside
  exact entry.returnOutside (eq ▸ inside)

private theorem canonical {base : Addr} {s : State} (entry : Entry base s) :
    ∃ t, Call base s t (5 * (output s).size + 3) (publicTrace base (output s).base (output s).size) ∧
      t.status = .Running ∧ keptState t = keptState s ∧ t.sp = s.sp ∧
      t.mem = s.mem.writeBytes (output s).base (encode (s.readReg64 .x1) (output s).size) ∧
      (∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a) := by
  have replay := fetchedCall entry.loaded entry.running entry.atEntry entry.length entry.writable
  obtain ⟨mem, ip, stack, status, frame⟩ := executeCall_effect base s entry.length (by
    exact grant_writable entry.writable)
  refine ⟨executeCall base s, ⟨replay, ip, firstTrace entry⟩, status.trans entry.running,
    executeCall_keeps entry.length entry.writable, stack, mem, ?_⟩
  intro a outside
  apply frame
  intro i inBounds eq
  apply outside
  rw [eq]
  exact region_offset (entry.outputFit) inBounds

private theorem actual {base : Addr} {s t : State} {steps : Nat} {trace : List Observation}
    (entry : Entry base s) (call : Call base s t steps trace) :
    steps = 5 * (output s).size + 3 ∧
      trace = publicTrace base (output s).base (output s).size ∧
      t.status = .Running ∧ keptState t = keptState s ∧ t.sp = s.sp ∧
      t.mem = s.mem.writeBytes (output s).base (encode (s.readReg64 .x1) (output s).size) ∧
      (∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨witness, witnessed, h⟩ := canonical entry
  obtain ⟨finish, count, events⟩ :=
    retires_first_unique call.retires witnessed.retires call.returns witnessed.returns call.first witnessed.first
  exact ⟨count, events, finish.symm ▸ h⟩

private theorem referenceResult {base : Addr} {s t : State} {steps : Nat} {trace : List Observation}
    (entry : Entry base s) (call : Call base s t steps trace) :
    t.mem.readBytes (output s).base (output s).size = encode (s.readReg64 .x1) (output s).size := by
  obtain ⟨_, _, _, _, _, memory, _⟩ := actual entry call
  rw [memory]
  have read := writeBytes_read s.mem (output s).base (encode (s.readReg64 .x1) (output s).size)
    (by simpa using entry.length)
  simpa only [encode_length] using read

private theorem encode_low {a b : BitVec 64} {n : Nat} (low : a.toNat % 256 ^ n = b.toNat % 256 ^ n) :
    encode a n = encode b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have divisible : 256 ^ n ∣ 256 ^ (n + 1) := ⟨256, Nat.pow_succ _ _⟩
    have rest : a.toNat % 256 ^ n = b.toNat % 256 ^ n := by
      rw [← Nat.mod_mod_of_dvd a.toNat divisible, ← Nat.mod_mod_of_dvd b.toNat divisible, low]
    have digit (v : Nat) :
        v / 256 ^ n % 256 = (v % 256 ^ (n + 1)) / 256 ^ n % 256 := by
      let x := 256 ^ n
      have pos : 0 < x := Nat.pow_pos (by decide)
      have split := Nat.mod_add_div v (256 ^ (n + 1))
      have repr : v = v % 256 ^ (n + 1) + x * (256 * (v / 256 ^ (n + 1))) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
        exact split.symm
      conv => lhs; rw [repr]
      rw [Nat.add_mul_div_left _ _ pos]
      simp [Nat.add_mod, x]
    have first : byteAt a n = byteAt b n := by
      apply BitVec.eq_of_toNat_eq
      change a.toNat / 256 ^ n % 256 = b.toNat / 256 ^ n % 256
      rw [digit a.toNat, digit b.toNat, low]
    simp [encode, first, ih rest]

private theorem patches_commute {s : State} (entryFit : (output s).Valid)
    (m : Memory) (writes : List (Addr × BitVec 8))
    (outside : ∀ w ∈ writes, ¬(output s).Contains w.1) :
    (applyWrites m writes).writeBytes (output s).base (encode (s.readReg64 .x1) (output s).size) =
      applyWrites (m.writeBytes (output s).base (encode (s.readReg64 .x1) (output s).size)) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have disjoint (i : Nat) (valid : i < (encode (s.readReg64 .x1) (output s).size).length) :
        w.1 ≠ (output s).base + BitVec.ofNat 64 i := by
      intro eq
      have conflict := outside w List.mem_cons_self
      apply conflict
      rw [eq]
      exact region_offset entryFit (by simpa using valid)
    have others : ∀ z ∈ tail, ¬(output s).Contains z.1 :=
      fun z member => outside z (List.mem_cons_of_mem _ member)
    unfold applyWrites
    simp only [List.foldl_cons]
    change (applyWrites (m.write8 w.1 w.2) tail).writeBytes _ _ =
      applyWrites ((m.writeBytes _ _).write8 w.1 w.2) tail
    rw [ih _ others, writeBytes_commute_patch _ _ _ _ _ disjoint]

private theorem tracesAgree {base : Addr} {a b a' b' : State} {ka kb : Nat}
    {left right : List Observation}
    (entryA : Entry base a) (entryB : Entry base b) (pub : SamePublic a b)
    (runA : Call base a a' ka left) (runB : Call base b b' kb right) :
    ka = kb ∧ left = right ∧ a'.pc = b'.pc := by
  obtain ⟨lenA, traceA, _⟩ := actual entryA runA
  obtain ⟨lenB, traceB, _⟩ := actual entryB runB
  rw [lenA, lenB, traceA, traceB, pub.pointer, pub.length, runA.returns, runB.returns, pub.link]
  exact ⟨rfl, rfl, rfl⟩

theorem baseline : Equal requirements where
  reference := fun _ _ _ _ _ entry call => by
    simpa only [ethlibEncode_eq_encode] using referenceResult entry call
  abi := by
    intro base s t steps trace entry call
    obtain ⟨_, _, _, kept, stack, _⟩ := actual entry call
    exact ⟨kept, stack, call.returns⟩
  memorySafety := by
    intro base s t steps trace entry call
    obtain ⟨_, actualTrace, _, _, _, _, frame⟩ := actual entry call
    refine ⟨?_, ?_, frame⟩
    · intro e seen
      rw [actualTrace] at seen
      exact ⟨trace_leaf _ _ _ _ seen, trace_granted _ _ _ _ seen,
        fun _ h => trace_inside entry seen h⟩
    · intro a write
      rw [actualTrace, trace_writes] at write
      obtain ⟨i, inRange, eq⟩ := List.mem_map.mp write
      rw [← eq]
      exact region_offset (entry.outputFit) (List.mem_range.mp inRange)
  termination := by
    intro base s entry
    obtain ⟨finish, run, _⟩ := canonical entry
    refine ⟨⟨finish, _, run, retires_stepsUntil run.retires run.first⟩, ?_⟩
    intro t native returns
    obtain ⟨steps, trace, retires, first⟩ := stepsUntil_retires native
    have call : Call base s t steps trace := ⟨retires, returns, first⟩
    obtain ⟨count, _, live, _⟩ := actual entry call
    exact ⟨⟨trace, count ▸ call⟩, by have bound := entry.length; omega, live⟩
  concurrency := by
    intro base s t steps trace entry call
    obtain ⟨_, events, _, _, _, memory, _⟩ := actual entry call
    constructor
    · intro writes outside
      rw [memory]
      exact patches_commute entry.outputFit _ _ outside
    · intro mid preLength postLength pre post _ afterRun pieces a b outsideCode outsideOutput
      refine retires_patch afterRun a b ?_ ?_ ?_
      · intro event member
        have inTrace : event ∈ trace := pieces.symm ▸ List.mem_append_right pre member
        rw [events] at inTrace
        exact ⟨trace_leaf _ _ _ _ inTrace, trace_granted _ _ _ _ inTrace⟩
      · intro event member j width eq
        have inTrace : event ∈ trace := pieces.symm ▸ List.mem_append_right pre member
        rw [events] at inTrace
        exact outsideCode (eq ▸ trace_inside entry inTrace width)
      · intro event member address written eq
        have inTrace : event ∈ trace := pieces.symm ▸ List.mem_append_right pre member
        have inWrites : address ∈ trace.filterMap Observation.write :=
          List.mem_filterMap.mpr ⟨event, inTrace, written⟩
        rw [events, trace_writes] at inWrites
        obtain ⟨j, index, eqAddr⟩ := List.mem_map.mp inWrites
        apply outsideOutput
        rw [eq, ← eqAddr]
        exact region_offset entry.outputFit (List.mem_range.mp index)
  publicTrace := fun _ _ _ _ _ _ _ _ _ ea eb pub a b => tracesAgree ea eb pub a b
  disclosure := by
    intro base a b a' b' ka kb left right ea eb pub low runA runB
    obtain ⟨_, length, _, _⟩ := pub
    unfold disclosed at low
    rw [← length] at low
    have same := encode_low low
    rw [referenceResult ea runA, referenceResult eb runB, ← length]
    exact same
  timing := by
    intro charge base a b a' b' ka kb left right ea eb pub runA runB
    rw [(tracesAgree ea eb pub runA runB).2.1]
  effects := by
    intro base s t steps trace entry call
    obtain ⟨_, events, _, keep, _, memory, _⟩ := actual entry call
    have traceKept := congrArg State.trace keep
    have oracleKept := congrArg State.oracleIdx keep
    have fsKept := congrArg State.fs keep
    have memoryBudgetKept := congrArg State.physMemAvail keep
    refine ⟨events.symm ▸ trace_leaf _ _ _, traceKept, oracleKept, fsKept, memoryBudgetKept, ?_⟩
    intro a
    rw [memory, writeBytes_perm]

end Discv5.StoreBE.ARM64

theorem ARM64.discv5_store_be.equal : Discv5.Baseline.Equal Discv5.StoreBE.ARM64.requirements :=
  Discv5.StoreBE.ARM64.baseline
