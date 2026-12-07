import Proofs.Discv5StoreBEEthLib
import Requirements.Discv5StoreBEX86_64
import Proofs.Discv5StoreBEX86_64Concurrency

namespace Discv5.StoreBE.X86_64
open X86
open Discv5.Baseline

private theorem region_offset {r : Region} (valid : r.Valid) {i : Nat} (offset : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fitRegion : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  have fit : r.base.toNat + i < 2 ^ 64 := by omega
  have index : i < 2 ^ 64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt fit]
  exact ⟨by omega, by omega⟩

private theorem trace_inside {base : Val} {s : Cpu} (entry : Entry base s) {e : Observation}
    (site : e ∈ publicTrace base s.regs.rsp (output s).size (output s).base)
    {byte : Nat} (width : byte < e.width) :
    (codeRegion base).Contains (e.fetch + BitVec.ofNat 64 byte) := by
  obtain ⟨i, _, fits, eq⟩ := trace_fetches site
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset entry.imageFit
  change i + byte < 31
  omega

private theorem expectedCall {base : Val} {s : Cpu} (entry : Entry base s) :
    let t := executeCall s
    let trace := publicTrace base s.regs.rsp (output s).size (output s).base
    Call base s t trace ∧ trace.length = 8 * (output s).size + 4 ∧ trace.length ≤ 68 ∧
    t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ keptRegs t.regs = keptRegs s.regs ∧
    t.mem = writeBytes s.mem (output s).base (encode s.regs.rsi (output s).size) ∧
    (∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a) := by
  obtain ⟨run, length, upper, returns, live, sp, abi, memory, frame⟩ :=
    fetchedCall_effect entry.loaded entry.running entry.atEntry entry.length entry.loopTarget
      entry.exitTarget entry.continuation entry.footprint
  refine ⟨⟨run, returns, ?_⟩, length, upper, live, sp, abi, memory, ?_⟩
  · intro event member eq
    have positive := (trace_fetches member).choose_spec.1
    have contained := trace_inside entry member (byte := 0) positive
    simp only [BitVec.add_zero] at contained
    exact entry.returnOutside (eq ▸ contained)
  · intro a outside
    apply frame
    intro i index eq
    apply outside
    rw [eq]
    exact region_offset entry.outputFit index

private theorem actual {base : Val} {s t : Cpu} {trace : List Observation}
    (entry : Entry base s) (call : Call base s t trace) :
    trace = publicTrace base s.regs.rsp (output s).size (output s).base ∧
    trace.length = 8 * (output s).size + 4 ∧ trace.length ≤ 68 ∧
    t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ keptRegs t.regs = keptRegs s.regs ∧
    keptExtras t = keptExtras s ∧
    t.mem = writeBytes s.mem (output s).base (encode s.regs.rsi (output s).size) ∧
    (∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a) := by
  obtain ⟨expected, length, bound, live, sp, abi, mem, frame⟩ := expectedCall entry
  obtain ⟨result, traceEq⟩ := retires_first_unique call.retires expected.retires
    call.returns expected.returns call.first expected.first
  exact ⟨traceEq, traceEq.symm ▸ length, traceEq.symm ▸ bound, result.symm ▸ live,
    result.symm ▸ sp, result.symm ▸ abi, result.symm ▸ executeCall_keeps s,
    result.symm ▸ mem, result.symm ▸ frame⟩

private theorem references {base : Val} {s t : Cpu} {trace : List Observation}
    (entry : Entry base s) (call : Call base s t trace) :
    outputBytes t.mem (output s) = encode s.regs.rsi (output s).size := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := actual entry call
  rw [mem]
  apply List.ext_getElem
  · simp [outputBytes]
  · intro i aBound bound
    simp only [outputBytes, List.getElem_map, List.getElem_range]
    exact writeBytes_get _ _ _ i bound (by simpa using entry.length)

private theorem tracesAgree {base : Val} {a b a' b' : Cpu} {left right : List Observation}
    (ea : Entry base a) (eb : Entry base b) (pub : SamePublic a b)
    (runA : Call base a a' left) (runB : Call base b b' right) :
    left = right ∧ a'.rip = b'.rip := by
  refine ⟨?_, runA.returns.trans (pub.link.trans runB.returns.symm)⟩
  rw [(actual ea runA).1, (actual eb runB).1, pub.pointer, pub.length, pub.stack]

private theorem encode_low {a b : BitVec 64} {n : Nat} (low : a.toNat % 256 ^ n = b.toNat % 256 ^ n) :
    encode a n = encode b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have factor : 256 ^ n ∣ 256 ^ (n + 1) := ⟨256, Nat.pow_succ _ _⟩
    have tail : a.toNat % 256 ^ n = b.toNat % 256 ^ n := by
      rw [← Nat.mod_mod_of_dvd a.toNat factor, ← Nat.mod_mod_of_dvd b.toNat factor, low]
    have digit (v : Nat) :
        v / 256 ^ n % 256 = (v % 256 ^ (n + 1)) / 256 ^ n % 256 := by
      let x := 256 ^ n
      have pos : 0 < x := Nat.pow_pos (by decide)
      have repr : v = v % 256 ^ (n + 1) + x * (256 * (v / 256 ^ (n + 1))) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
        exact (Nat.mod_add_div _ _).symm
      conv => lhs; rw [repr]
      rw [Nat.add_mul_div_left _ _ pos]
      simp [Nat.add_mod, x]
    have first : byteAt a n = byteAt b n := by
      apply BitVec.eq_of_toNat_eq
      change a.toNat / 256 ^ n % 256 = b.toNat / 256 ^ n % 256
      rw [digit a.toNat, digit b.toNat, low]
    simp [encode, first, ih tail]

private theorem patches_readEq {m m' : Mem} (eq : ReadEq m m') (patches : List (Val × BitVec 8)) :
    ReadEq (applyWrites m patches) (applyWrites m' patches) := by
  induction patches generalizing m m' with
  | nil => exact eq
  | cons p rest ih => exact ih (readEq_patch eq p.1 p.2)

private theorem patches_commute (s : Cpu) (fit : (output s).Valid)
    (m : Mem) (patches : List (Val × BitVec 8))
    (outside : ∀ p ∈ patches, ¬(output s).Contains p.1) :
    ReadEq (writeBytes (applyWrites m patches) (output s).base (encode s.regs.rsi (output s).size))
      (applyWrites (writeBytes m (output s).base (encode s.regs.rsi (output s).size)) patches) := by
  induction patches generalizing m with
  | nil => intro _; rfl
  | cons p rest ih =>
    have disjoint (i : Nat) (valid : i < (encode s.regs.rsi (output s).size).length) :
        p.1 ≠ (output s).base + BitVec.ofNat 64 i := by
      intro eq
      have conflict := outside p List.mem_cons_self
      apply conflict
      rw [eq]
      exact region_offset fit (by simpa using valid)
    have others : ∀ p ∈ rest, ¬(output s).Contains p.1 :=
      fun q member => outside q (List.mem_cons_of_mem _ member)
    intro addr
    exact (ih (m.write p.1 p.2) others addr).trans
      (patches_readEq (writeBytes_commute m _ _ _ _ disjoint) rest addr)

theorem baseline : Equal requirements where
  reference := fun _ _ _ _ e c => by
    simpa only [ethlibEncode_eq_encode] using references e c
  abi := by
    intro base s t trace entry call
    obtain ⟨_, _, _, _, stack, kept, extra, _⟩ := actual entry call
    exact ⟨kept, extra, stack, call.returns⟩
  memorySafety := by
    intro base s t trace entry call
    obtain ⟨events, _, _, _, _, _, _, _, frame⟩ := actual entry call
    refine ⟨?_, events.symm ▸ trace_reads _ _ _ _, ?_, frame⟩
    · intro e seen
      rw [events] at seen
      exact ⟨trace_leaf _ _ _ _ _ seen, fun _ h => trace_inside entry seen h⟩
    · intro a writes
      rw [events, trace_writes] at writes
      obtain ⟨i, index, eq⟩ := List.mem_map.mp writes
      rw [← eq]
      exact region_offset entry.outputFit (List.mem_range.mp index)
  termination := by
    intro base s entry
    obtain ⟨run, exactCount, _⟩ := expectedCall entry
    refine ⟨⟨_, _, run, exactCount⟩, ?_⟩
    intro t trace call
    obtain ⟨_, count, bound, live, _⟩ := actual entry call
    exact ⟨count, bound, live⟩
  concurrency := by
    intro base s t trace entry call
    obtain ⟨events, _, _, _, _, _, _, mem, _⟩ := actual entry call
    constructor
    · intro patches outside
      rw [mem]
      exact patches_commute s entry.outputFit s.mem patches outside
    · intro mid before after _ afterRun split a b outsideCode outsideStack outsideOutput
      have seen (e : Observation) (h : e ∈ after) : e ∈ trace :=
        split.symm ▸ List.mem_append_right before h
      refine retires_patch afterRun a b ?_ ?_ ?_ ?_ _ ⟨rfl, fun _ => rfl⟩
      · intro i bound eq
        exact outsideCode (eq ▸ region_offset entry.imageFit bound)
      · intro e member
        have h := seen e member
        rw [events] at h
        exact trace_leaf _ _ _ _ _ h
      · intro e member addr size observedRead i offset eq
        have access : (addr, size) ∈ trace.filterMap Observation.read :=
          List.mem_filterMap.mpr ⟨e, seen e member, observedRead⟩
        rw [events, trace_reads] at access
        have same : (addr, size) = (s.regs.rsp, 8) := List.mem_singleton.mp access
        cases same
        exact outsideStack (eq ▸ region_offset entry.stackFit offset)
      · intro e member address writes eq
        have h : address ∈ trace.filterMap Observation.write :=
          List.mem_filterMap.mpr ⟨e, seen e member, writes⟩
        rw [events, trace_writes] at h
        obtain ⟨i, index, whereAt⟩ := List.mem_map.mp h
        apply outsideOutput
        rw [eq, ← whereAt]
        exact region_offset entry.outputFit (List.mem_range.mp index)
  publicTrace := fun _ _ _ _ _ _ _ ea eb pub runA runB => tracesAgree ea eb pub runA runB
  disclosure := by
    intro base a b a' b' left right ea eb pub low runA runB
    unfold disclosed at low
    rw [← pub.length] at low
    rw [references ea runA, references eb runB, ← pub.length]
    exact encode_low low
  timing := by
    intro charge base a b a' b' left right ea eb pub runA runB
    rw [(tracesAgree ea eb pub runA runB).1]
  effects := by
    intro base s t trace entry call
    obtain ⟨events, _, _, _, _, _, extra, _, frame⟩ := actual entry call
    refine ⟨events.symm ▸ trace_leaf _ _ _ _, extra, ?_⟩
    intro i index
    apply frame
    intro inside
    have existsIndex : ∃ j, j < (output s).size ∧
        s.regs.rsp + BitVec.ofNat 64 i = (output s).base + BitVec.ofNat 64 j := by
      let p := s.regs.rsp + BitVec.ofNat 64 i
      have ⟨start, stop⟩ := inside
      change (output s).base.toNat ≤ p.toNat at start
      change p.toNat < (output s).base.toNat + (output s).size at stop
      let j := p.toNat - (output s).base.toNat
      have bound : j < (output s).size := by dsimp [j]; omega
      refine ⟨j, bound, ?_⟩
      have valid : (output s).base.toNat + (output s).size ≤ 2 ^ 64 := entry.outputFit
      have small : j < 2 ^ 64 := by omega
      have fit : (output s).base.toNat + j < 2 ^ 64 := by omega
      change p = _
      apply BitVec.eq_of_toNat_eq
      have target : ((output s).base + BitVec.ofNat 64 j).toNat = (output s).base.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit]
      rw [target]
      dsimp [j]
      omega
    obtain ⟨j, small, eq⟩ := existsIndex
    exact entry.footprint.returnSlot j small i index eq

end Discv5.StoreBE.X86_64

theorem X86_64.discv5_store_be.equal : Discv5.Baseline.Equal Discv5.StoreBE.X86_64.requirements :=
  Discv5.StoreBE.X86_64.baseline
