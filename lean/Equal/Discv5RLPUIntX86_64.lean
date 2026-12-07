import Proofs.Discv5RLPUIntEthLib
import Requirements.Discv5RLPUIntX86_64
import Proofs.Discv5RLPUIntX86_64Replay
import Proofs.Discv5StoreBEX86_64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.X86_64

open X86 Discv5.Baseline

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private theorem separated {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    Separation s.rip s.regs.rsp s.regs.rdi (result s).length := by
  constructor
  · intro i hi j hj eq
    have c := in_region (r := code s) entry.codeExtent j hj
    have o := in_region (r := output s) entry.outputExtent i hi
    exact entry.codeSeparate _ c (eq.symm ▸ o)
  · intro i hi j hj eq
    have c := in_region (r := returnSlot s) entry.stackExtent j hj
    have o := in_region (r := output s) entry.outputExtent i hi
    exact entry.stackSeparate _ c (eq.symm ▸ o)

private def TraceEvent (base stack p : Address) (n : Nat) (ev : Access) : Prop :=
  (∃ off, ev.ip = base + BitVec.ofNat 64 off ∧ 0 < ev.width ∧ off + ev.width ≤ 86) ∧
    (∀ addr, ev.read = some addr → addr = stack) ∧
    (∀ addr byte, ev.write = some (addr, byte) → ∃ j < n, addr = p + BitVec.ofNat 64 j)

private theorem trace_plain (base stack p : Address) (off width n : Nat) (pos : 0 < width)
    (small : off + width ≤ 86) : TraceEvent base stack p n (plain base off width) :=
  ⟨⟨off, rfl, pos, small⟩, by simp [plain], by simp [plain]⟩

private theorem trace_returned (base stack p : Address) (off n : Nat) (small : off + 1 ≤ 86) :
    TraceEvent base stack p n (returned base off stack) :=
  ⟨⟨off, rfl, Nat.zero_lt_succ _, small⟩, by simp [returned], by simp [returned]⟩

private theorem trace_written (base stack p : Address) (off width n : Nat) (pos : 0 < n) (nonempty : 0 < width) (small : off + width ≤ 86)
    (value : BitVec 8) : TraceEvent base stack p n (written base off width p value) := by
  refine ⟨⟨off,rfl,nonempty,small⟩, by simp [written], ?_⟩
  intro addr byte h
  have pair := Prod.mk.inj (Option.some.inj h)
  exact ⟨0,pos,by simpa using pair.1.symm⟩

private theorem loop_event {base stack p : Address} {v : BitVec 64} {n : Nat} {ev : Access}
    (h : ev ∈ loopTrace base stack v n p) : TraceEvent base stack p n ev := by
  induction n generalizing p with
  | zero =>
    simp only [loopTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact trace_plain _ _ _ 82 3 0 (by decide) (by decide)
    · exact trace_returned _ _ _ 85 0 (by decide)
  | succ n ih =>
    simp only [loopTrace, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail
    · exact trace_plain _ _ _ 62 4 _ (by decide) (by decide)
    · exact trace_plain _ _ _ 66 3 _ (by decide) (by decide)
    · exact trace_plain _ _ _ 69 3 _ (by decide) (by decide)
    · exact trace_written _ _ _ 72 2 _ (by omega) (by decide) (by decide) _
    · exact trace_plain _ _ _ 74 3 _ (by decide) (by decide)
    · exact trace_plain _ _ _ 77 3 _ (by decide) (by decide)
    · exact trace_plain _ _ _ 80 2 _ (by decide) (by decide)
    · obtain ⟨site, read, writes⟩ := ih tail
      refine ⟨site, read, ?_⟩
      intro addr byte hw
      obtain ⟨i, hi, eq⟩ := writes addr byte hw
      exact ⟨1 + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem trace_event {s : Cpu} {ev : Access} (h : ev ∈ callTrace s) :
    TraceEvent s.rip s.regs.rsp s.regs.rdi (result s).length ev := by
  have size := reference_length s.regs.rsi
  change (result s).length = _ at size
  simp only [callTrace, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with rfl | rfl | rest
  · exact trace_plain _ _ _ 0 3 _ (by decide) (by decide)
  · exact trace_plain _ _ _ 3 2 _ (by decide) (by decide)
  · split at rest
    next zero =>
      have small : s.regs.rsi.toNat < 128 := by rw [zero]; decide
      rw [if_pos small] at size
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl | rfl
      · exact trace_written _ _ _ 5 3 _ (by omega) (by decide) (by decide) _
      · exact trace_plain _ _ _ 8 4 _ (by decide) (by decide)
      · exact trace_returned _ _ _ 12 _ (by decide)
    next _ =>
      split at rest
      next small =>
        rw [if_pos small] at size
        simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
        rcases rest with rfl | rfl | rfl | rfl | rfl
        · exact trace_plain _ _ _ 13 7 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 20 2 _ (by decide) (by decide)
        · exact trace_written _ _ _ 22 3 _ (by omega) (by decide) (by decide) _
        · exact trace_plain _ _ _ 25 4 _ (by decide) (by decide)
        · exact trace_returned _ _ _ 29 _ (by decide)
      next large =>
        rw [if_neg large] at size
        simp only [List.cons_append, List.nil_append, List.mem_cons] at rest
        rcases rest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail
        · exact trace_plain _ _ _ 13 7 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 20 2 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 30 4 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 34 4 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 38 4 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 42 7 _ (by decide) (by decide)
        · exact trace_written _ _ _ 49 2 _ (by omega) (by decide) (by decide) _
        · exact trace_plain _ _ _ 51 3 _ (by decide) (by decide)
        · exact trace_plain _ _ _ 54 8 _ (by decide) (by decide)
        · obtain ⟨site, read, writes⟩ := loop_event tail
          refine ⟨site, read, ?_⟩
          intro addr byte hw
          obtain ⟨i, hi, eq⟩ := writes addr byte hw
          exact ⟨1 + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem call_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {ev : Access} (seen : ev ∈ callTrace s) : Granted authority s ev := by
  obtain ⟨⟨off, loc, width, endAt⟩, read, write⟩ := trace_event seen
  refine ⟨width, ?_, ?_, ?_⟩
  · intro j hj
    rw [loc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := in_region (r := code s) entry.codeExtent (off + j) (by change _ < 86; omega)
    exact ⟨inside, entry.codeExecutable _ inside⟩
  · intro addr eventRead
    obtain rfl := read addr eventRead
    refine ⟨rfl, ?_⟩
    intro j hj
    have inside := in_region (r := returnSlot s) entry.stackExtent j hj
    exact ⟨inside, entry.stackReadable _ inside⟩
  · intro addr byte eventWrite
    obtain ⟨j, hj, rfl⟩ := write addr byte eventWrite
    have inside := in_region (r := output s) entry.outputExtent j hj
    exact ⟨inside, entry.outputWritable _ inside⟩

private theorem loop_memory (m : Mem) (base stack p : Address) (value : BitVec 64) (n : Nat) :
    (loopTrace base stack value n p).foldl applyWrite m = writeBytes m p (Discv5.StoreBE.encode value n) := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.foldl_append, List.foldl_cons, List.foldl_nil, plain, written,
      applyWrite, writeBytes, Discv5.StoreBE.encode]
    exact ih _ _

private theorem call_memory (s : Cpu) : (callTrace s).foldl applyWrite s.mem = writeBytes s.mem (output s).base (result s) := by
  by_cases z : s.regs.rsi = 0#64 <;> by_cases h : s.regs.rsi.toNat < 128 <;>
    simp [callTrace, z, h, plain, written, returned, applyWrite, output, result, reference, payload,
      Discv5.StoreBE.X86_64.writeBytes, loop_memory] <;> simp_all

private theorem call_length (s : Cpu) : (callTrace s).length ≤ 69 := by
  have loopSize (base stack p : Address) (v : BitVec 64) (n : Nat) :
      (loopTrace base stack v n p).length = 7 * n + 2 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace, ih]; omega
  have maxCount := lengthBytes_bound s.regs.rsi
  by_cases z : s.regs.rsi = 0#64 <;> by_cases h : s.regs.rsi.toNat < 128 <;> simp [callTrace, z, h, loopSize] <;> omega

private theorem replay_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.rip = stop) (br : b.rip = stop)
    (ax : ∀ ev ∈ xs, ev.ip ≠ stop) (bx : ∀ ev ∈ ys, ev.ip ≠ stop) : a = b ∧ xs = ys := by
  have obsIp (i : Instr) (s : Cpu) : (observe i s).ip = s.rip := by
    unfold observe
    split <;> rfl
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (bx _ List.mem_cons_self ((obsIp _ _).trans ar))
  | next i live fetch member step frame memory rest ih =>
    cases right with
    | done => exact False.elim (ax _ List.mem_cons_self ((obsIp _ _).trans br))
    | next j _ fetch' _ step' _ _ rest' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases step.symm.trans step'
      obtain ⟨rfl,rfl⟩ := ih rest' ar br
        (fun e h => ax e (List.mem_cons_of_mem _ h)) (fun e h => bx e (List.mem_cons_of_mem _ h))
      exact ⟨rfl,rfl⟩

private theorem complete_unique {s a b : Cpu} {xs ys : List Access}
    (left : Completed s a xs) (right : Completed s b ys) : a = b ∧ xs = ys :=
  replay_unique left.1 right.1 left.2.1 right.2.1 left.2.2 right.2.2

private theorem completed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ t, Completed s t (callTrace s) ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (output s).base + BitVec.ofNat 64 (result s).length := by
  obtain ⟨t, run, ret, rsp, result⟩ := replay entry.loaded entry.live entry.nonzeroTarget entry.longTarget entry.loopTarget
    entry.returnTarget (separated entry)
  refine ⟨t, ⟨run, ret, ?_⟩, rsp, result⟩
  intro ev seen eq
  have grant := call_grant entry seen
  have inside : (code s).Contains ev.ip := by simpa using (grant.2.1 0 grant.1).1
  exact entry.returnOutside (eq ▸ inside)

private theorem completed_facts {authority : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry authority s) (run : Completed s t trace) :
    trace = callTrace s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (output s).base + BitVec.ofNat 64 (result s).length := by
  obtain ⟨_, main, rsp, result⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := complete_unique run main
  exact ⟨rfl,rsp,result⟩


private theorem same_result {a b : Cpu} (same : SamePublic a b) : result a = result b := by
  simp only [result, same.2.2.1]

private theorem same_trace {a b : Cpu} (same : SamePublic a b) : callTrace a = callTrace b := by
  simp only [callTrace, same.1, same.2.1, same.2.2.1, same.2.2.2.1]

private theorem patch_reads (m : Mem) (p : Address) (bytes : List (BitVec 8)) (i : Nat)
    (inside : i < bytes.length) (limit : bytes.length ≤ 9) :
    (writeBytes m p bytes).read (p + BitVec.ofNat 64 i) = bytes[i] := by
  cases bytes with
  | nil => contradiction
  | cons byte rest =>
    have small : rest.length ≤ 8 := by simp at limit; omega
    cases i with
    | zero =>
      have apart (j : Nat) (hj : j < rest.length) : p ≠ p + 1#64 + BitVec.ofNat 64 j := by
        intro eq
        have zero : 0#64 = BitVec.ofNat 64 (1+j) :=
          (BitVec.add_right_inj p).mp (by simpa only [BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using eq)
        have num := congrArg BitVec.toNat zero
        simp [Nat.mod_eq_of_lt (show 1 + j < 2^64 by omega)] at num
        omega
      have untouched := Discv5.StoreBE.X86_64.writeBytes_frame (m.write p byte) (p + 1#64) p rest apart
      change ((Discv5.StoreBE.X86_64.writeBytes (m.write p byte) (p + 1#64) rest).read (p + 0#64)) = byte
      rw [BitVec.add_zero, untouched, Mem.read_write_same]
    | succ i =>
      have insideTail : i < rest.length := by simp at inside; omega
      change (Discv5.StoreBE.X86_64.writeBytes (m.write p byte) (p + 1#64) rest).read
        (p + BitVec.ofNat 64 (i+1)) = rest[i]'insideTail
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact Discv5.StoreBE.X86_64.writeBytes_get _ _ _ i insideTail small

private theorem commute_peer {authority : Authority} {s : Cpu} (entry : Entry authority s) (m : Mem)
    (writes : List (Address × BitVec 8)) (peer : PeerWrites s writes) :
    Discv5.StoreBE.X86_64.ReadEq (writeBytes (applyWrites m writes) (output s).base (result s))
      (applyWrites (writeBytes m (output s).base (result s)) writes) := by
  open Discv5.StoreBE.X86_64 (ReadEq readEq_patch writeBytes_commute) in
  have respects {a b : Mem} (h : ReadEq a b) (writes : List (Address × BitVec 8)) :
      ReadEq (applyWrites a writes) (applyWrites b writes) := by
    induction writes generalizing a b with
    | nil => exact h
    | cons w tail ih => exact ih (readEq_patch h w.1 w.2)
  induction writes generalizing m with
  | nil => intro _; rfl
  | cons w tail ih =>
    have apart (i : Nat) (hi : i < (result s).length) : w.1 ≠ (output s).base + BitVec.ofNat 64 i := by
      intro eq
      apply (peer _ List.mem_cons_self).2.1
      rw [eq]
      exact in_region entry.outputExtent i hi
    have later : PeerWrites s tail := fun z hz => peer z (List.mem_cons_of_mem _ hz)
    intro addr
    exact (ih (m.write w.1 w.2) later addr).trans
      (respects (Discv5.StoreBE.X86_64.writeBytes_commute m (output s).base w.1 (result s) w.2 apart)
        tail addr)

private theorem reference_result :
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      t.mem = writeBytes s.mem (output s).base (result s) ∧
        t.regs.rax = (output s).base + BitVec.ofNat 64 (result s).length := by
  intro authority s t trace entry run
  obtain ⟨tc, _, ptr⟩ := completed_facts entry run
  exact ⟨run.1.memory.trans (tc.symm ▸ call_memory s), ptr⟩

private theorem abi : requirements.abi := by
  intro authority s t trace entry run
  exact ⟨run.2.1, (completed_facts entry run).2.1,
    (congrArg Cpu.ms run.1.frame).symm.trans entry.live, run.1.frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro authority s t trace entry run
  refine ⟨fun _ h => call_grant entry ((completed_facts entry run).1 ▸ h), ?_⟩
  intro addr outside
  rw [(reference_result authority s t trace entry run).1]
  apply Discv5.StoreBE.X86_64.writeBytes_frame
  intro i hi h
  exact outside (h.symm ▸ in_region entry.outputExtent i hi)

private theorem termination : requirements.termination := by
  intro authority s entry
  obtain ⟨t, run, _⟩ := completed entry
  exact ⟨t, callTrace s, run, call_length s, fun _ _ other => complete_unique other run⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro authority s t trace writes entry run peer ev member
    obtain ⟨_, fetch, read, write⟩ := (memory_safety authority s t trace entry run).1 ev member
    refine ⟨?_, ?_, ?_⟩
    · intro j hj w hw eq
      exact (peer w hw).1 (eq ▸ (fetch j hj).1)
    · intro addr h j hj w hw eq
      exact (peer w hw).2.2 (eq ▸ ((read addr h).2 j hj).1)
    · intro addr byte written w hw eq
      exact (peer w hw).2.1 (eq ▸ (write addr byte written).1)
  · intro authority s t trace writes entry run peer
    rw [(reference_result authority s t trace entry run).1]
    exact commute_peer entry s.mem writes peer

private theorem public_trace : requirements.publicTrace := by
  intro authA authB a b af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).1, (completed_facts eb hb).1, same_trace same]

private theorem disclosure : requirements.disclosure := by
  intro authA authB a b af bf ta tb ea eb same ha hb
  obtain ⟨ma, pa⟩ := reference_result authA a af ta ea ha
  obtain ⟨mb, pb⟩ := reference_result authB b bf tb eb hb
  have sameBytes := same_result same
  refine ⟨public_trace authA authB a b af bf ta tb ea eb same ha hb, ?_,
    ha.2.1.trans (same.2.2.2.2.trans hb.2.1.symm), ?_⟩
  · have ptr : (output a).base = (output b).base := same.2.1
    rw [pa, pb, ptr, sameBytes]
  · intro i hi
    have validA : i < (result a).length := hi
    have validB : i < (result b).length := sameBytes ▸ validA
    change af.mem.read ((output a).base + BitVec.ofNat 64 i) =
      bf.mem.read ((output b).base + BitVec.ofNat 64 i)
    rw [ma, mb, patch_reads _ _ _ i validA (reference_bound _),
      patch_reads _ _ _ i validB (reference_bound _)]
    have agreed := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) sameBytes
    simpa only [getElem!_pos (result a) i validA, getElem!_pos (result b) i validB] using agreed

private theorem timing : requirements.timing := by
  intro cost authA authB a b af bf ta tb ea eb same ha hb
  rw [public_trace authA authB a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ run => run.frame⟩
  intro i member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact True.intro | rfl

theorem verified : EqualStatement where
  reference := by
    intro authority s t trace entry run
    dsimp only
    rw [ethlibReference_eq]
    exact reference_result authority s t trace entry run
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.RLPUInt.X86_64

theorem X86_64.discv5_rlp_uint.equal : Discv5.RLPUInt.X86_64.EqualStatement :=
  Discv5.RLPUInt.X86_64.verified
