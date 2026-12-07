import Proofs.Discv5RLPBytesEthLib
import Requirements.Discv5RLPBytesX86_64
import Proofs.Discv5RLPBytesX86_64Replay
import Proofs.Discv5StoreBEX86_64Contract

set_option linter.unusedSimpArgs false

namespace Discv5.RLPBytes.X86_64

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

private def Fits (base stack source target : Address) (nr nw : Nat) (ev : Access) : Prop :=
  (∃ off, ev.ip = base + BitVec.ofNat 64 off ∧ 0 < ev.width ∧ off + ev.width ≤ 109) ∧
    (∀ a n, ev.read = some (a,n) → (a = stack ∧ n = 8) ∨
      (n = 1 ∧ ∃ i < nr, a = source + BitVec.ofNat 64 i)) ∧
    (∀ a b, ev.write = some (a,b) → ∃ j < nw, a = target + BitVec.ofNat 64 j)

private theorem fits_plain (base stack src dst : Address) (nr nw off width : Nat)
    (positive : 0 < width) (fit : off + width ≤ 109) :
    Fits base stack src dst nr nw (plain base off width) :=
  ⟨⟨off, rfl, positive, fit⟩, by simp [plain], by simp [plain]⟩

private theorem fits_ret (base stack src dst : Address) (nr nw off : Nat)
    (fit : off + 1 ≤ 109) : Fits base stack src dst nr nw (returned base off stack) := by
  refine ⟨⟨off, rfl, by change 0 < 1; decide, fit⟩, ?_, by simp [returned]⟩
  intro a n h
  exact .inl (Prod.mk.inj (Option.some.inj h).symm)

private theorem fits_litread (base stack src dst : Address) (nr nw : Nat) (positive : 0 < nr) :
    Fits base stack src dst nr nw (readLiteral base src) := by
  refine ⟨⟨6, rfl, by change 0 < 3; decide, by change 6 + 3 ≤ 109; decide⟩, ?_, by simp [readLiteral]⟩
  intro a n h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  exact .inr ⟨rfl, 0, positive, by simp⟩

private theorem fits_write (base stack src dst : Address) (nr nw off : Nat) (b : BitVec 8)
    (fit : off + 2 ≤ 109) (has : 0 < nw) :
    Fits base stack src dst nr nw (written base off 2 dst b) := by
  refine ⟨⟨off,rfl,by change 0 < 2; decide,fit⟩, by simp [written], ?_⟩
  intro a b h
  exact ⟨0,has,by simpa using (Prod.mk.inj (Option.some.inj h)).1.symm⟩

private theorem fits_shift {base stack src dst : Address} {nr nw sr sw nr' nw' : Nat} {ev : Access}
    (h : Fits base stack (src + BitVec.ofNat 64 sr) (dst + BitVec.ofNat 64 sw) nr nw ev)
    (r : sr+nr ≤ nr') (w : sw+nw ≤ nw') : Fits base stack src dst nr' nw' ev := by
  refine ⟨h.1, ?_, ?_⟩
  · intro a n read
    rcases h.2.1 a n read with onStack | ⟨width,i,hi,eq⟩
    · exact .inl onStack
    · exact .inr ⟨width,sr+i,by omega,by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩
  · intro a b report
    obtain ⟨i,hi,eq⟩ := h.2.2 a b report
    exact ⟨sw+i,by omega,by simpa only [BitVec.ofNat_add,BitVec.add_assoc] using eq⟩

private theorem loop_fits {base sp src dst : Address} {v : BitVec 64} {n nr : Nat} {ev : Access}
    (hit : ev ∈ loopTrace base v n dst) : Fits base sp src dst nr n ev := by
  induction n generalizing dst with
  | zero => simp [loopTrace] at hit
  | succ n ih =>
    simp only [loopTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
    · exact fits_plain _ _ _ _ _ _ 77 4 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 81 3 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 84 3 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ _ 87 _ (by decide) (by omega)
    · exact fits_plain _ _ _ _ _ _ 89 3 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 92 3 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 95 2 (by decide) (by decide)
    · exact fits_shift (sr := 0) (sw := 1) (by simpa using ih rest) (by omega) (by omega)

private theorem header_fits {base sp src dst : Address} {v : BitVec 64} {nr : Nat} {ev : Access}
    (hit : ev ∈ headerTrace base dst v) : Fits base sp src dst nr (header v).length ev := by
  by_cases small : v.toNat ≤ 55
  · simp only [headerTrace, if_pos small, List.mem_cons, List.not_mem_nil, or_false] at hit
    rw [header_length, if_pos small]
    rcases hit with rfl | rfl | rfl | rfl
    · exact fits_plain _ _ _ _ _ _ 32 6 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ _ 38 _ (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 40 3 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 43 2 (by decide) (by decide)
  · simp only [headerTrace, if_neg small,List.cons_append,List.nil_append,List.mem_cons] at hit
    rw [header_length, if_neg small]
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
    · exact fits_plain _ _ _ _ _ _ 45 4 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 49 4 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 53 4 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 57 7 (by decide) (by decide)
    · exact fits_write _ _ _ _ _ _ 64 _ (by decide) (by omega)
    · exact fits_plain _ _ _ _ _ _ 66 3 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 69 8 (by decide) (by decide)
    · exact fits_shift (sr := 0) (sw := 1) (by simpa using loop_fits (nr := nr) rest) (by omega) (by omega)

private theorem copy_fits {base sp src dst : Address} {bytes : List (BitVec 8)} {ev : Access}
    (hit : ev ∈ copyTrace base dst src sp bytes) :
    Fits base sp src dst bytes.length bytes.length ev := by
  induction bytes generalizing src dst with
  | nil =>
    simp only [copyTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact fits_plain _ _ _ _ _ _ 103 2 (by decide) (by decide)
    · exact fits_plain _ _ _ _ _ _ 105 3 (by decide) (by decide)
    · exact fits_ret _ _ _ _ _ _ 108 (by decide)
  | cons b rest ih =>
    simp only [copyTrace,List.mem_cons] at hit
    rcases hit with rfl | remaining
    · refine ⟨⟨103,rfl,by change 0 < 2; decide,by change 103 + 2 ≤ 109; decide⟩,?_,?_⟩
      · intro a n h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
        exact .inr ⟨rfl,0,by simp,by simp⟩
      · intro a value h
        exact ⟨0,by simp,by simpa using (Prod.mk.inj (Option.some.inj h)).1.symm⟩
    · exact fits_shift (sr := 1) (sw := 1) (ih remaining) (by simp; omega) (by simp; omega)

private theorem general_fits {s : Cpu} {ev : Access} (h : ¬literal s)
    (hit : ev ∈ [plain s.rip 23 3, plain s.rip 26 4, plain s.rip 30 2] ++
      headerTrace s.rip (dst s) (length s) ++ [plain s.rip 97 3, plain s.rip 100 3] ++
      copyTrace s.rip (dst s + BitVec.ofNat 64 (header (length s)).length) (src s) s.regs.rsp (dataBytes s)) :
    Fits s.rip s.regs.rsp (src s) (dst s) (input s).size (output s).size ev := by
  have size : (output s).size = (header (length s)).length + (dataBytes s).length := by
    change (result s).length = _
    rw [general_result h, List.length_append]
  rcases List.mem_append.mp hit with lead | tail
  · rcases List.mem_append.mp lead with head | rest
    · rcases List.mem_append.mp head with first | headerSeen
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
        rcases first with rfl | rfl | rfl
        · exact fits_plain _ _ _ _ _ _ 23 3 (by decide) (by decide)
        · exact fits_plain _ _ _ _ _ _ 26 4 (by decide) (by decide)
        · exact fits_plain _ _ _ _ _ _ 30 2 (by decide) (by decide)
      · exact fits_shift (sr := 0) (sw := 0) (by simpa using header_fits (nr := (input s).size) headerSeen)
          (by omega) (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
      rcases rest with rfl | rfl
      · exact fits_plain _ _ _ _ _ _ 97 3 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ _ 100 3 (by decide) (by decide)
  · exact fits_shift (sr := 0) (sw := (header (length s)).length) (by simpa using copy_fits tail)
      (by change 0 + (dataBytes s).length ≤ (length s).toNat; rw [data_length]; omega) (by omega)

private theorem trace_fits {s : Cpu} {ev : Access} (hit : ev ∈ callTrace s) :
    Fits s.rip s.regs.rsp (src s) (dst s) (input s).size (output s).size ev := by
  simp only [callTrace,List.cons_append,List.nil_append,List.mem_cons] at hit
  rcases hit with rfl | rfl | rest
  · exact fits_plain _ _ _ _ _ _ 0 4 (by decide) (by decide)
  · exact fits_plain _ _ _ _ _ _ 4 2 (by decide) (by decide)
  · by_cases one : length s = 1#64
    · simp only [one, if_true, true_and, List.cons_append, List.nil_append, List.mem_cons] at rest
      rcases rest with rfl | rfl | rfl | tail
      · exact fits_litread _ _ _ _ _ _ (by change 0 < (length s).toNat; rw [one]; decide)
      · exact fits_plain _ _ _ _ _ _ 9 5 (by decide) (by decide)
      · exact fits_plain _ _ _ _ _ _ 14 2 (by decide) (by decide)
      · by_cases small : (s.mem.read (src s)).toNat < 128
        · simp only [if_pos small,List.mem_cons,List.not_mem_nil,or_false] at tail
          have size : (output s).size = 1 := congrArg List.length (literal_result ⟨one,small⟩)
          rcases tail with rfl | rfl | rfl
          · exact fits_write _ _ _ _ _ _ 16 _ (by decide) (by omega)
          · exact fits_plain _ _ _ _ _ _ 18 4 (by decide) (by decide)
          · exact fits_ret _ _ _ _ _ _ 22 (by decide)
        · apply general_fits (fun h => small h.2)
          simpa [small, one, List.append_assoc] using tail
    · apply general_fits (fun h => one h.1)
      simpa [one,List.append_assoc] using rest

private theorem call_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {ev : Access} (seen : ev ∈ callTrace s) : Granted authority s ev := by
  obtain ⟨⟨off, pc, positive, fit⟩, reads, writes⟩ := trace_fits seen
  refine ⟨positive, ?_, ?_, ?_⟩
  · intro j hj
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
    have h := in_region (r := code s) entry.codeExtent (off+j) (by change _ < 109; omega)
    exact ⟨h, entry.codeExecutable _ h⟩
  · intro a n h j hj
    rcases reads a n h with ⟨rfl,rfl⟩ | ⟨rfl,i,hi,rfl⟩
    · have fit := in_region (r := returnSlot s) entry.stackExtent j hj
      exact ⟨.inr fit,entry.stackReadable _ fit⟩
    · have zero : j = 0 := by omega
      subst j
      have fit := in_region (r := input s) entry.inputExtent i hi
      simpa using ⟨Or.inl fit,entry.inputReadable _ fit⟩
  · intro a byte h
    obtain ⟨i,hi,rfl⟩ := writes a byte h
    have fit := in_region (r := output s) entry.outputExtent i hi
    exact ⟨fit,entry.outputWritable _ fit⟩

private theorem call_memory (s : Cpu) :
    (callTrace s).foldl applyWrite s.mem = writeBytes s.mem (output s).base (result s) := by
  by_cases one : length s = 1#64
  · by_cases small : (s.mem.read (src s)).toNat < 128
    · rw [literal_result ⟨one,small⟩]
      simp [callTrace, one, small, output, plain, written, returned, readLiteral, applyWrite,
        writeBytes, Discv5.StoreBE.X86_64.writeBytes]
    · rw [general_result (fun h => small h.2), write_append]
      simp [callTrace, one, small, output, plain, readLiteral, applyWrite, header_writes, copy_writes]
  · rw [general_result (fun h => one h.1), write_append]
    simp [callTrace, one, output, plain, applyWrite, header_writes, copy_writes]

private theorem call_length (s : Cpu) : (callTrace s).length ≤ 76 + (length s).toNat := by
  have loopSize (base p : Address) (v : BitVec 64) (n : Nat) :
      (loopTrace base v n p).length = 7*n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [loopTrace,ih]; omega
  have copySize (base p q sp : Address) (bs : List (BitVec 8)) :
      (copyTrace base p q sp bs).length = bs.length+3 := by
    induction bs generalizing p q with
    | nil => rfl
    | cons b rest ih => simp [copyTrace,ih]
  have count : lengthBytes (length s) ≤ 8 := Discv5.RLPHeader.lengthBytes_bound _
  by_cases one : length s = 1#64 <;> by_cases small : (s.mem.read (src s)).toNat < 128 <;>
    by_cases h : (length s).toNat ≤ 55 <;>
      simp [callTrace, one, small, h, headerTrace, loopSize, copySize, data_length] <;> omega

private theorem replay_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.rip = stop) (br : b.rip = stop)
    (ax : ∀ ev ∈ xs, ev.ip ≠ stop) (bx : ∀ ev ∈ ys, ev.ip ≠ stop) : a = b ∧ xs = ys := by
  have obsIp (i : Instr) (s : Cpu) : (observe i s).ip = s.rip := by
    unfold observe
    split <;> first | rfl | (split <;> rfl)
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
  have apart (i : Nat) (hi : i < (input s).size) (j : Nat) (hj : j < (output s).size) :
      src s + BitVec.ofNat 64 i ≠ dst s + BitVec.ofNat 64 j := by
    intro eq
    have left := in_region (r := input s) entry.inputExtent i hi
    have right := in_region (r := output s) entry.outputExtent j hj
    exact entry.inputSeparate _ left (eq.symm ▸ right)
  obtain ⟨t, run, ret, rsp, result⟩ := replay entry.loaded entry.live entry.directionClear
    entry.codeCanonical entry.returnTarget (separated entry) apart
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


private theorem same_result {a b : Cpu} (same : SamePublic a b) : result a = result b :=
  congrArg reference same.2.2.2.2.1

private theorem same_trace {a b : Cpu} (same : SamePublic a b) : callTrace a = callTrace b := by
  simp only [callTrace]
  by_cases one : length a = 1#64
  · have other : length b = 1#64 := same.2.2.2.1.symm.trans one
    have bytes := same.2.2.2.2.1
    rw [data_one one, data_one other] at bytes
    have sameByte := (List.cons.inj bytes).1
    rw [sameByte, same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1, same.2.2.2.2.2.1]
  · have other : length b ≠ 1#64 := fun h => one (same.2.2.2.1.trans h)
    simp only [one, other, if_false, false_and]
    rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1, same.2.2.2.2.2.1]

private theorem patch_reads (m : Mem) (p : Address) (bytes : List (BitVec 8)) (i : Nat)
    (inside : i < bytes.length) (limit : bytes.length ≤ 2^64) :
    (writeBytes m p bytes).read (p + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing m p i with
  | nil => contradiction
  | cons byte rest ih =>
    have small : rest.length ≤ 2^64 := by simp at limit; omega
    cases i with
    | zero =>
      have apart (j : Nat) (hj : j < rest.length) : p ≠ p + 1#64 + BitVec.ofNat 64 j := by
        intro eq
        have zero : 0#64 = BitVec.ofNat 64 (1+j) :=
          (BitVec.add_right_inj p).mp (by simpa only [BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using eq)
        have num := congrArg BitVec.toNat zero
        simp at limit
        simp [Nat.mod_eq_of_lt (show 1 + j < 2^64 by omega)] at num
        omega
      have untouched := Discv5.StoreBE.X86_64.writeBytes_frame (m.write p byte) (p + 1#64) p rest apart
      change (writeBytes (m.write p byte) (p + 1#64) rest).read (p + 0#64) = byte
      rw [BitVec.add_zero, untouched, Mem.read_write_same]
    | succ i =>
      have insideTail : i < rest.length := by simp at inside; omega
      change (writeBytes (m.write p byte) (p + 1#64) rest).read
        (p + BitVec.ofNat 64 (i+1)) = rest[i]'insideTail
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact ih _ _ i insideTail small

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

private theorem ethlib_reference_result : requirements.reference := by
  intro authority s t trace entry run
  have fits : (dataBytes s).length < 2^64 := by
    rw [data_length s]
    exact (length s).isLt
  exact ⟨result s, ethlib_equivalent (dataBytes s) fits, reference_result authority s t trace entry run⟩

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
    · intro addr n seen j hj w hw eq
      rcases (read addr n seen j hj).1 with data | stack
      · exact (peer w hw).2.2.2 (eq ▸ data)
      · exact (peer w hw).2.2.1 (eq ▸ stack)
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
    ha.2.1.trans (same.2.2.2.2.2.2.trans hb.2.1.symm), ?_⟩
  · have ptr : (output a).base = (output b).base := same.2.1
    rw [pa, pb, ptr, sameBytes]
  · intro i hi
    have validA : i < (result a).length := hi
    have validB : i < (result b).length := sameBytes ▸ validA
    change af.mem.read ((output a).base + BitVec.ofNat 64 i) =
      bf.mem.read ((output b).base + BitVec.ofNat 64 i)
    have boundA := ea.outputExtent
    have boundB := eb.outputExtent
    change (dst a).toNat + (result a).length ≤ 2^64 at boundA
    change (dst b).toNat + (result b).length ≤ 2^64 at boundB
    rw [ma, mb, patch_reads _ _ _ i validA (by omega), patch_reads _ _ _ i validB (by omega)]
    have agreed := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) sameBytes
    simpa only [getElem!_pos (result a) i validA, getElem!_pos (result b) i validB] using agreed

private theorem timing : requirements.timing := by
  intro cost authA authB a b af bf ta tb ea eb same ha hb
  rw [public_trace authA authB a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ run => run.frame⟩
  intro i member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | rfl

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

end Discv5.RLPBytes.X86_64

theorem X86_64.discv5_rlp_bytes.equal : Discv5.RLPBytes.X86_64.EqualStatement :=
  Discv5.RLPBytes.X86_64.verified
