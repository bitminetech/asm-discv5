import Proofs.Discv5ShellNowX86_64LinuxPreserved

namespace Discv5.ShellNow.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem peer_return {g : Grants} {s : Cpu} (entry : Entry g s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : continuation (patch s a b) = continuation s := by
  unfold continuation patch
  apply Mem.readN_congr
  intro j fit
  apply Mem.read_write_ne
  intro equal
  exact outside.2.2 (equal ▸ region_offset _ entry.returnSlotValid j fit)

theorem peer_entry {g : Grants} {s : Cpu} (entry : Entry g s) (a : Val) (b : BitVec 8)
    (outside : Peer s a) : Entry g (patch s a b) := by
  have returned := peer_return entry a b outside
  refine { entry with
    loaded := ?_
    resume := ?_
    returnOutside := ?_ }
  · intro i fit
    change (s.mem.write a b).read (s.rip + BitVec.ofNat 64 i) = _
    rw [Mem.read_write_ne]
    · exact entry.loaded i fit
    · intro eq
      exact outside.1 (eq ▸ region_offset _ entry.codeValid i fit)
  · change canonical (continuation (patch s a b)) = true ∧ g.executable (continuation (patch s a b))
    rw [returned]; exact entry.resume
  · change ¬(text s.rip).Contains (continuation (patch s a b))
    rw [returned]; exact entry.returnOutside

theorem peer_public (s : Cpu) (c : ClockCompletion) (a : Val) (b : BitVec 8)
    (ret : continuation (patch s a b) = continuation s) : PublicEq s (patch s a b) c c :=
  ⟨rfl, rfl, ret.symm, rfl, rfl⟩

def ReadEq (m n : Mem) : Prop := ∀ address, m.read address = n.read address

theorem readEq_write {m n : Mem} (same : ReadEq m n) (a : Val) (v : BitVec 8) :
    ReadEq (m.write a v) (n.write a v) := by
  intro p
  by_cases eq : p = a
  · subst p; simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

theorem commute_one (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases first : q = a
  · subst q; simp [apart]
  · by_cases second : q = p
    · subst q; simp [apart.symm]
    · simp [first, second]

theorem commute_many {m n : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq n (m.write a b)) (p v : Val) (count : Nat)
    (away : ∀ i < count, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (n.writeN p v count) ((m.writeN p v count).write a b) := by
  induction count generalizing m n p v with
  | zero => exact same
  | succ count ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < count) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    have edge : ReadEq (n.write p (v.setWidth 8)) ((m.write p (v.setWidth 8)).write a b) :=
      fun q => (readEq_write same p (v.setWidth 8) q).trans (commute_one m a p b (v.setWidth 8) head q)
    exact ih edge _ _ tail

theorem commute_partial {m n : Mem} {a p : Val} {b : BitVec 8}
    (writes : List (Fin 16 × BitVec 8)) (same : ReadEq n (m.write a b))
    (away : ∀ i : Fin 16, a ≠ p + BitVec.ofNat 64 i.val) :
    ReadEq (writes.foldl (fun data (i, byte) => data.write (p + BitVec.ofNat 64 i.val) byte) n)
      ((writes.foldl (fun data (i, byte) => data.write (p + BitVec.ofNat 64 i.val) byte) m).write a b) := by
  induction writes generalizing m n with
  | nil => exact same
  | cons pair rest ih =>
    obtain ⟨i, value⟩ := pair
    simp only [List.foldl_cons]
    apply ih
    intro q
    exact (readEq_write same _ _ q).trans (commute_one m a _ b value (away i) q)

theorem clock_commutes {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion)
    (a : Val) (b : BitVec 8) (outside : Peer s a) :
    ReadEq (c.writeMemory (timespec s.regs.rsp).base (s.mem.write a b))
      ((c.writeMemory (timespec s.regs.rsp).base s.mem).write a b) := by
  have low (i : Nat) (fit : i < 8) : a ≠ (timespec s.regs.rsp).base + BitVec.ofNat 64 i := by
    intro same
    exact outside.2.1 (same ▸ loan_in_frame (loanByte entry i (by omega)))
  have high (i : Nat) (fit : i < 8) : a ≠ (timespec s.regs.rsp).base + 8 + BitVec.ofNat 64 i := by
    intro same
    exact outside.2.1 (same ▸ loan_in_frame (loanHighByte entry i fit))
  cases c with
  | sample value saved =>
    simp only [ClockCompletion.writeMemory, Mem.writeSize]
    apply commute_many _ _ _ 8 high
    exact commute_many (fun _ => rfl) _ _ 8 low
  | error errno positive bounded writes saved =>
    simp only [ClockCompletion.writeMemory]
    apply commute_partial writes (fun _ => rfl)
    intro i same
    exact outside.2.1 (same ▸ loan_in_frame (loanByte entry i.val i.isLt))

theorem result_memory {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    (finalState c s).mem = c.writeMemory (timespec s.regs.rsp).base s.mem := by
  have args := ready_arguments s entry.live
  have state := preparation_state s entry.live
  have mem : (clocked c s).mem = c.writeMemory (timespec s.regs.rsp).base s.mem := by
    simp only [clocked, completeClock]
    rw [args.2.2, state.2.2.2.2.2.2.2.2.2]
  cases c with
  | sample value saved => exact (success_returned entry value saved).2.2.2.2.trans mem
  | error errno positive bounded writes saved =>
    exact (error_returned entry (.error errno positive bounded writes saved)
      (errorNonzero errno positive bounded)).2.2.2.2.trans mem

theorem concurrency_proof : requirements.concurrency := by
  intro g c s t events entry complete a b outside
  let patched := patch s a b
  have otherEntry : Entry g patched := peer_entry entry a b outside
  have other := run otherEntry c
  have pub : PublicEq s patched c c := peer_public s c a b (peer_return entry a b outside)
  have traces : events = programTrace c patched :=
    publicTrace_proof g g c c s patched t (finalState c patched) events (programTrace c patched)
      entry otherEntry pub complete other
  have output : (finalState c patched).regs.rax = t.regs.rax :=
    (disclosure_proof g g c c s patched t (finalState c patched) events (programTrace c patched)
      entry otherEntry pub complete other).symm
  have firstSP := (abi_proof g c s t events entry complete).2.2.1
  have nextSP := (abi_proof g c patched (finalState c patched) (programTrace c patched) otherEntry other).2.2.1
  refine ⟨finalState c patched, ?_, output, ?_, ?_⟩
  · rw [traces]; exact other
  · change (finalState c patched).regs.rsp = t.regs.rsp
    rw [nextSP, firstSP]; rfl
  · intro address
    have verified := run entry c
    obtain ⟨same, _⟩ := complete.1.unique verified.1 complete.2 verified.2
    subst t
    change (finalState c patched).mem.read address = ((finalState c s).mem.write a b).read address
    rw [result_memory otherEntry c, result_memory entry c]
    exact clock_commutes entry c a b outside address

end Discv5.ShellNow.X86_64.Linux
