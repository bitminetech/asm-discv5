import Proofs.Discv5OwnedKeyX86_64Run

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

private theorem public_length {a b : Cpu} (same : PublicEq a b) (i : Candidate) :
    sameLength a i = sameLength b i := by simp only [sameLength, same.length]

private theorem public_hit {a b : Cpu} (same : PublicEq a b) (i : Candidate) :
    hit a i = hit b i := by
  rw [hit_check, hit_check, ← public_length same i]
  cases length : sameLength a i
  · rfl
  · have matched : keyLength a = BitVec.ofNat 64 (count i) := beq_iff_eq.mp length
    have keyEq (k : Nat) (inside : k < count i) : keyByte a k = keyByte b k :=
      same.bytes k (input_size matched ▸ inside)
    have both : Discv5.Reference.byteEqual (keyByte a) (fun k => (tableKey i)[k]!) (count i) =
        Discv5.Reference.byteEqual (keyByte b) (fun k => (tableKey i)[k]!) (count i) := by
      unfold Discv5.Reference.byteEqual
      apply congrArg (fun (v : Bool) => if v then 1 else 0)
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      apply forall_congr'
      intro k
      apply imp_congr_right
      intro hi
      rw [keyEq k (List.mem_range.mp hi)]
    rw [both]

private theorem public_row {a b : Cpu} (same : PublicEq a b) (i : Nat) :
    rowAddress a i = rowAddress b i := by simp only [rowAddress, metadata, same.rip]

private theorem public_name {a b : Cpu} (same : PublicEq a b) (i : Candidate) :
    nameAddress a i = nameAddress b i := by simp only [nameAddress, names, same.rip]

private theorem public_probe {a b : Cpu} (same : PublicEq a b) (i : Candidate) :
    probeTrace a i = probeTrace b i := by
  simp only [probeTrace, same.rip, public_row same i, public_name same i, public_length same i, same.key, callEvent, spillAddress, same.rsp]

private theorem public_walk {a b : Cpu} (same : PublicEq a b) (n index : Nat) :
    scanTrace a index n = scanTrace b index n := by
  induction n generalizing index with
  | zero => simp only [scanTrace, same.rip]
  | succ n ih =>
    simp only [scanTrace, public_probe same, public_hit same, same.rip, ih]

private theorem public_result {a b : Cpu} (same : PublicEq a b) : result a = result b := by
  have hitEq (n index : Nat) : scanHit a index n = scanHit b index n := by
    induction n generalizing index with
    | zero => rfl
    | succ n ih => simp only [scanHit, public_hit same, ih]
  rw [result_scan a, result_scan b, hitEq]

theorem public_trace {au bu : Authority} {a b af bf : Cpu} {ta tb : List Access} (same : PublicEq a b)
    (left : Execution au a af ta) (right : Execution bu b bf tb) : ta = tb := by
  rw [left.events, right.events]
  simp only [fullTrace, prepareTrace, prologueTrace, prologueEvent, restoreTrace, spillAddress,
    public_walk same, same.rip, same.rsp]

theorem disclosed {au bu : Authority} {a b af bf : Cpu} {ta tb : List Access} (same : PublicEq a b)
    (left : Execution au a af ta) (right : Execution bu b bf tb) : af.regs.rax = bf.regs.rax :=
  left.result.trans ((public_result same).trans right.result.symm)

theorem peer_safe {a : Authority} {s t : Cpu} {trace : List Access} (run : Execution a s t trace)
    (peer : Address) (separate : Independent s peer) :
    (∀ ev ∈ trace, (∀ i < ev.length, ev.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.read = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.write = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer)) ∧
    t.mem.read peer = s.mem.read peer := by
  refine ⟨?_, run.frame peer (separate (stack s) (by simp))⟩
  intro e listed
  obtain ⟨_, fetch, read, write⟩ := run.grants e listed
  refine ⟨?_, ?_, ?_⟩
  · intro i hi eq
    rcases (fetch i hi).1 with caller | callee
    · exact separate (callerCode s) (by simp) (eq ▸ caller)
    · exact separate (calleeCode s) (by simp) (eq ▸ callee)
  · intro p width found i hi eq
    rcases (read p width found i hi).1 with src | metaHit | name | frame | ret
    · exact separate (input s) (by simp) (eq ▸ src)
    · exact separate (metadata s) (by simp) (eq ▸ metaHit)
    · exact separate (names s) (by simp) (eq ▸ name)
    · exact separate (stack s) (by simp) (eq ▸ frame)
    · exact separate (returnSlot s) (by simp) (eq ▸ ret)
  · intro p width found i hi eq
    exact separate (stack s) (by simp) (eq ▸ (write p width found i hi).1)

end Discv5.OwnedKey.X86_64
