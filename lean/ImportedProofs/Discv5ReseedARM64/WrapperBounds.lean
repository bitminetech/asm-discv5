import ImportedProofs.Discv5ReseedARM64.FullSpec
import ImportedProofs.Discv5ReseedARM64.ReseedARM64

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported

theorem child_scope_subsets {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (p : Word) :
    ((shaBorrowScope target (childState s target) 88).protected p → (reseedScope base target s).protected p) ∧
    ((shaBorrowScope target (childState s target) 88).exclusive p → (reseedScope base target s).exclusive p) := by
  obtain ⟨sp, input, output, _, _, _⟩ := child_registers entry
  have stackIn : (callerStack (childState s target)).Contains p → (stackRegion s).Contains p := by
    intro member
    change (Region.mk ((childState s target).sp - 416#64) 416).Contains p at member
    rw [sp, privateSP] at member
    have addr : s.sp - 192#64 - 416#64 = s.sp - 608#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    change (Region.mk (s.sp - 192#64 - 416#64) 416).Contains p at member
    rw [addr] at member
    exact local_stack_in entry 608 416 (by decide) (by decide) p member
  have inputIn : (callerInput (childState s target) 88).Contains p → (stackRegion s).Contains p := by
    intro member
    unfold callerInput at member
    rw [input, privateSP] at member
    exact local_stack_in entry 192 88 (by decide) (by decide) p member
  have outputIn : (callerOutput (childState s target)).Contains p → (keyRegion s).Contains p := by
    intro member
    unfold callerOutput at member
    rw [output] at member
    exact member
  have exclusive : (shaBorrowScope target (childState s target) 88).exclusive p →
      (reseedScope base target s).exclusive p := fun h => h.elim (fun a => .inl (outputIn a)) (fun a => .inr (stackIn a))
  refine ⟨?_, exclusive⟩
  rintro ((inp | img) | writable)
  · exact .inr (.inr (inputIn inp))
  · exact .inl (.inr (.inr img))
  · exact .inr (exclusive writable)

theorem child_access_scope {base target : Word} {branch : BitVec 32} {s out : State}
    {fpcr : BitVec 32} {obs : List InstructionObservation}
    (entry : Entry base target branch s)
    (serial : SerialReseed base target branch s out fpcr obs) :
    ∀ e ∈ obs, CallAccess (reseedScope base target s) (observedAccessEvent e) := by
  obtain ⟨other, _, result⟩ := serial.importedTrace
  obtain ⟨audit, audited⟩ := result.auditedTrace
  intro e member
  have inner := observed_call_access target (childState s target) (message s) 88
    (Discv5.ARM64.SHA256.modelAuthority (childState s target).mem) (child_permissions entry) audit obs audited.safe e member
  exact ⟨fun p h => (child_scope_subsets entry p).1 (inner.1 p h),
    fun p h => (child_scope_subsets entry p).2 (inner.2.1 p h), inner.2.2⟩

def DataWithin (scope : BorrowScope) (data : List DataAccess) : Prop :=
  ∀ a ∈ data, ∀ k < a.bytes,
    if a.write then scope.exclusive (a.address + BitVec.ofNat 64 k)
    else scope.protected (a.address + BitVec.ofNat 64 k)

theorem observed_scope {base target : Word} {s : State} {obs : InstructionObservation}
    (pc : ∃ off : Nat, off + 4 ≤ 136 ∧ obs.pc = base + BitVec.ofNat 64 off)
    (valid : (reseedImage base).Valid)
    (data : DataWithin (reseedScope base target s) obs.accesses) :
    CallAccess (reseedScope base target s) (observedAccessEvent obs) := by
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨i, bound, rfl⟩ | ⟨a, hit, mode, i, bound, rfl⟩)
    · obtain ⟨off, fit, atPC⟩ := pc
      rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact .inl (.inr (.inl (caller_region_contains_offset (reseedImage base) valid (off + i) (by change off + i < 136; omega))))
    · simpa only [mode, Bool.false_eq_true, if_false] using data a hit i bound
  · rintro p ⟨a, hit, mode, i, bound, rfl⟩
    simpa only [mode, if_true] using data a hit i bound

theorem stack_within {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (below off : Nat) (within : below ≤ 608)
    (fit : off + 8 ≤ below) (k : Nat) (bound : k < 8) :
    (stackRegion s).Contains (s.sp - BitVec.ofNat 64 below + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply local_stack_in entry below below within (by omega)
  apply caller_region_contains_offset
  · change (s.sp - BitVec.ofNat 64 below).toNat + below ≤ 2^64
    have save := entry.stackReserve
    rw [stack_address s below (by omega)]
    have max := s.sp.isLt
    omega
  · change off + k < below
    omega

theorem key_within {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (off : Nat) (fit : off + 8 ≤ 32) (k : Nat) (bound : k < 8) :
    (keyRegion s).Contains (keyAddress s + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (keyRegion s) (key_region_valid entry) (off + k) (by change off + k < 32; omega)

theorem entropy_within {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (off : Nat) (fit : off + 8 ≤ 32) (k : Nat) (bound : k < 8) :
    (entropyRegion s).Contains (entropyAddress s + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (entropyRegion s) entry.entropyValid (off + k) (by change off + k < 32; omega)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

local macro "reseed_stack_address" : tactic =>
  `(tactic| first | rfl | omega |
    (simp [BitVec.add_assoc, BitVec.sub_eq_add_neg, keyAddress, entropyAddress] <;> bv_decide))

local macro "reseed_key_address" : tactic =>
  `(tactic| simp only [keyAddress, Discv5.Reseed.keyOffset, BitVec.add_assoc] <;> bv_decide)

private theorem entry_pcs (base stack node entropy : Word) (o : InstructionObservation)
    (h : o ∈ entryTrace base stack node entropy) :
    ∃ n : Nat, n + 4 ≤ 136 ∧ o.pc = base + BitVec.ofNat 64 n := by
  simp only [entryTrace, saveTrace, allocateTrace, headerTrace, payloadTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨4, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨8, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨12, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨16, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨20, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨24, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨28, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨32, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨36, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨40, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨44, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨48, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨52, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨56, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨60, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨64, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨68, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨72, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨76, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨80, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨84, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨88, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨92, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨96, by decide, by simp [observation, linear, BitVec.add_assoc]⟩

private theorem exit_pcs (base stack link : Word) (o : InstructionObservation)
    (h : o ∈ exitTrace (base + 104#64) stack link) :
    ∃ n : Nat, n + 4 ≤ 136 ∧ o.pc = base + BitVec.ofNat 64 n := by
  simp only [exitTrace, loadsTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨104, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨108, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨112, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨116, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨120, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨124, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨128, by decide, by simp [observation, linear, BitVec.add_assoc]⟩
  · exact ⟨132, by decide, by simp [observation, linear, BitVec.add_assoc]⟩

theorem entry_scope {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (o : InstructionObservation)
    (h : o ∈ entryTrace base s.sp (s.readReg64 .x0) (s.readReg64 .x1)) :
    CallAccess (reseedScope base target s) (observedAccessEvent o) := by
  apply observed_scope (entry_pcs _ _ _ _ _ h) entry.ownCodeValid
  intro a present k small
  simp only [entryTrace, saveTrace, allocateTrace, headerTrace, payloadTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [observation, linear, pairAccess, List.mem_cons, List.not_mem_nil, or_false] at present
  all_goals first | (rcases present with rfl | rfl) | subst a
  all_goals change k < 8 at small
  all_goals simp only [Bool.false_eq_true, if_false, if_true, BitVec.add_assoc]
  · refine .inr ?_
    convert stack_within entry 96 0 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 8 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 16 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 24 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 32 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 40 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 48 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 56 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 64 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 72 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 80 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 96 88 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 0 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 8 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 16 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inl ?_)
    convert key_within entry 0 (by decide) k small using 1 <;> reseed_key_address
  · refine .inr (.inl ?_)
    convert key_within entry 8 (by decide) k small using 1 <;> reseed_key_address
  · refine .inr ?_
    convert stack_within entry 192 24 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 32 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inl ?_)
    convert key_within entry 16 (by decide) k small using 1 <;> reseed_key_address
  · refine .inr (.inl ?_)
    convert key_within entry 24 (by decide) k small using 1 <;> reseed_key_address
  · refine .inr ?_
    convert stack_within entry 192 40 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 48 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inl (.inl ?_)
    convert entropy_within entry 0 (by decide) k small using 1 <;> reseed_stack_address
  · refine .inl (.inl ?_)
    convert entropy_within entry 8 (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 56 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 64 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inl (.inl ?_)
    convert entropy_within entry 16 (by decide) k small using 1 <;> reseed_stack_address
  · refine .inl (.inl ?_)
    convert entropy_within entry 24 (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 72 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr ?_
    convert stack_within entry 192 80 (by decide) (by decide) k small using 1 <;> reseed_stack_address

theorem exit_scope {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (o : InstructionObservation)
    (h : o ∈ exitTrace (base + 104#64) (privateSP s) (s.readReg64 .x30)) :
    CallAccess (reseedScope base target s) (observedAccessEvent o) := by
  apply observed_scope (exit_pcs _ _ _ _ h) entry.ownCodeValid
  have place : privateSP s + 96#64 = s.sp - 96#64 := by
    simp [privateSP, localStackBytes, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intro a present k small
  simp only [exitTrace, loadsTrace, place, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [observation, linear, pairAccess, List.mem_cons, List.not_mem_nil, or_false] at present
  all_goals first | (rcases present with rfl | rfl) | subst a
  all_goals change k < 8 at small
  all_goals simp only [Bool.false_eq_true, if_false, BitVec.add_assoc]
  · refine .inr (.inr ?_)
    convert stack_within entry 96 80 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 88 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 64 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 72 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 48 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 56 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 32 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 40 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 16 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 24 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 0 (by decide) (by decide) k small using 1 <;> reseed_stack_address
  · refine .inr (.inr ?_)
    convert stack_within entry 96 8 (by decide) (by decide) k small using 1 <;> reseed_stack_address

theorem full_access_scope {base target : Word} {branch : BitVec 32} {s out : State}
    {fpcr : BitVec 32} {obs : List InstructionObservation}
    (entry : Entry base target branch s)
    (serial : SerialReseed base target branch s out fpcr obs) :
    ∀ e ∈ combinedTrace base target s obs, CallAccess (reseedScope base target s) (observedAccessEvent e) := by
  intro e h
  simp only [combinedTrace, List.mem_append, List.mem_singleton] at h
  rcases h with ((first | h) | child) | last
  · exact entry_scope entry e first
  · subst e
    exact observed_scope ⟨100, by decide, rfl⟩ entry.ownCodeValid (by simp [DataWithin, observation])
  · exact child_access_scope entry serial e child
  · exact exit_scope entry e last

end Discv5.Reseed.ARM64
