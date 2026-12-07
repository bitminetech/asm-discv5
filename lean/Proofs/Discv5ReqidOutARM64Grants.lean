import Proofs.Discv5ReqidOutARM64Call
import Requirements.Discv5ReqidOutARM64

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in setupTrace saveTrace read_from_byte_grants)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

theorem caller_fetch_grant {s : State} (entry : Entry s) (site : Site) :
    s.mem.canExec (sitePC s.pc site) 4 = true ∧
      ∀ i < 4, (callerCode s).Contains (sitePC s.pc site + BitVec.ofNat 64 i) := by
  refine ⟨(entry.callerImage site).2.1, ?_⟩
  intro i hi
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in entry.callerValid
  change 4 * site.val + i < 80
  have bound := site.isLt
  omega

theorem plain_granted {s : State} (entry : Entry s) (site : Site) :
    Granted s ⟨sitePC s.pc site, none, none⟩ :=
  ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    by simp, by simp⟩

theorem stack_write_granted {s : State} (entry : Entry s) (site : Site)
    (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc site, none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  refine ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    by simp, ?_⟩
  intro p width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal.symm)
  refine ⟨stack_grant entry [] off 16 fits, fun i hi => Or.inr ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change off + i < 96; omega)

theorem stack_read_granted {s : State} (entry : Entry s) (site : Site)
    (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc site, some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  refine ⟨(caller_fetch_grant entry site).1, fun i hi => Or.inl ((caller_fetch_grant entry site).2 i hi),
    ?_, by simp⟩
  intro p width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal.symm)
  refine ⟨read_from_byte_grants _ _ _ ?_, fun i hi => Or.inr (Or.inr ?_)⟩
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stackRead (off + i) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change off + i < 96; omega)

theorem length_read_granted {s : State} (entry : Entry s) :
    Granted s ⟨sitePC s.pc 11, some (lengthAddress s, 8), none⟩ := by
  refine ⟨(caller_fetch_grant entry 11).1, fun i hi => Or.inl ((caller_fetch_grant entry 11).2 i hi),
    ?_, by simp⟩
  intro p width equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal.symm)
  exact ⟨entry.lengthRead, fun i hi => Or.inr (Or.inl (offset_in (length_valid entry) hi))⟩

theorem save_granted {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) :
    ∀ e ∈ saveTrace s n, Granted s e := by
  induction n with
  | zero => simp [saveTrace]
  | succ n ih =>
    intro e seen
    rw [saveTrace, List.mem_append] at seen
    rcases seen with earlier | last
    · exact ih (by omega) e earlier
    · have site : n + 2 < 20 := by omega
      have lastGrant := stack_write_granted entry ⟨n + 2, site⟩ (16 * (n + 1)) (by omega)
      rw [List.mem_singleton] at last
      subst e
      exact lastGrant

theorem prepare_granted {s : State} (entry : Entry s) :
    ∀ e ∈ prepareTrace s, Granted s e := by
  intro e seen
  rw [prepareTrace, setupTrace, List.mem_append, List.mem_append] at seen
  rcases seen with (first | saves) | args
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl
    · have grant := stack_write_granted entry 0 0 (by decide)
      change Granted s ⟨s.pc + 0#64, none, some ((stack s).base + 0#64, 16)⟩ at grant
      simpa only [BitVec.add_zero] using grant
    · exact plain_granted entry 1
  · exact save_granted entry 5 (by decide) _ saves
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at args
    rcases args with rfl | rfl | rfl | rfl | rfl
    · exact plain_granted entry 7
    · exact plain_granted entry 8
    · exact plain_granted entry 9
    · exact plain_granted entry 10
    · exact length_read_granted entry

theorem adapt_granted {initial s : State} (entry : Entry initial) (cursor : Cursor initial 12 s) (args : ChildArgs initial s)
    (e : RLPBytes.ARM64.Access) (grant : RLPBytes.ARM64.Granted (childState initial s) e) :
    Granted initial (adapt e) := by
  have m : (childState initial s).mem = spilled initial := cursor.mem
  obtain ⟨code, executable, readable, writable⟩ := grant
  rw [m, spilled, Memory.canExec, writeBytes_allPerm] at executable
  refine ⟨executable, fun i hi => Or.inr (code i hi), ?_, ?_⟩
  · intro p width equal
    cases read : e.read with
    | none => simp [adapt, read] at equal
    | some a =>
      have pair : (a, 1) = (p, width) := Option.some.inj (by simpa only [adapt, read, Option.map_some] using equal)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      obtain ⟨hit, permit⟩ := readable a read
      rw [child_input args] at hit
      have initialGrant := input_read_permission a hit
      refine ⟨initialGrant, fun i hi => Or.inl ?_⟩
      have z : i = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  · intro p width equal
    cases write : e.write with
    | none => simp [adapt, write] at equal
    | some w =>
      obtain ⟨a, byte⟩ := w
      have pair : (a, 1) = (p, width) := Option.some.inj (by simpa only [adapt, write, Option.map_some] using equal)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      obtain ⟨hit, permit⟩ := writable a byte write
      rw [child_output args] at hit
      rw [m, spilled, Memory.canWrite, writeBytes_allPerm] at permit
      refine ⟨permit, fun i hi => Or.inl ?_⟩
      have z : i = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
where
  input_read_permission (a : Address) (hit : (input initial).Contains a) :
      initial.mem.canRead a 1 = true := by
    let j := a.toNat - (source initial).toNat
    have lower : (source initial).toNat ≤ a.toNat := hit.1
    have upper : a.toNat < (source initial).toNat + (length initial).toNat := hit.2
    have inside : j < (input initial).size := by
      change j < (length initial).toNat
      unfold j
      omega
    have eq : (input initial).base + BitVec.ofNat 64 j = a := by
      apply BitVec.eq_of_toNat_eq
      have bound := a.isLt
      change (source initial + BitVec.ofNat 64 j).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have jfit : j < 2^64 := by unfold j; omega
      have sumfit : (source initial).toNat + j < 2^64 := by unfold j; omega
      rw [Nat.mod_eq_of_lt jfit, Nat.mod_eq_of_lt sumfit]
      unfold j
      omega
    rw [← eq]
    exact entry.inputRead j inside

theorem restore_granted {s : State} (entry : Entry s) (n : Nat) (fits : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, Granted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e seen
    rw [restoreTrace, List.mem_append] at seen
    rcases seen with earlier | later
    · exact ih (by omega) e earlier
    · rw [List.mem_singleton] at later
      subst e
      unfold restoreEvent Discv5.Bucket.ARM64.slot
      rw [show 8 * (2 * (5 - n)) = 16 * (5 - n) by omega]
      exact stack_read_granted entry (restoreSite n) (16 * (5 - n)) (by omega)

theorem finish_granted {s : State} (entry : Entry s) :
    ∀ e ∈ finishTrace s, Granted s e := by
  intro e seen
  rw [finishTrace, List.mem_append] at seen
  rcases seen with earlier | later
  · exact restore_granted entry 5 (by decide) e earlier
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at later
    rcases later with rfl | rfl
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_read_granted entry 18 0 (by decide)
    · exact plain_granted entry 19

end Discv5.ReqidOut.ARM64
