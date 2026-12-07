import Proofs.Discv5EmitRecordARM64Loans

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem action_result {actual : Nat} {s t : State} (entry : Entry actual s)
    (result : Discv5.Action.ARM64.Result (actionEntryState s) t)
    (perms : ∀ a, t.mem.perm a = s.mem.perm a) :
    Boundary s t.mem ∧
    (if Fits s then
      t.readReg64 .x0 = (actionBytes s).base ∧
      t.mem.read64 (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.ARM64.used s + (length (cachedLength s))) ∧
      (∀ i < (length (cachedLength s)), t.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) =
        (⟨Action.bufferHeader + Discv5.Action.ARM64.used s, (length (cachedLength s)), Discv5.Action.ARM64.used s + (length (cachedLength s)), kind⟩ :
          Action.Reservation).byte i) ∧
      ∀ a, ¬(actionStack s).Contains a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        t.mem.cells a = (spilled s).cells a
    else t.readReg64 .x0 = 0 ∧ ∀ a, ¬ (actionStack s).Contains a → t.mem.cells a = (spilled s).cells a) := by
  let u := actionEntryState s
  obtain ⟨_, buffer, capacity, used⟩ := action_reads entry
  have exactFrame : Discv5.Action.ARM64.frame u = actionStack s := by
    change Region.mk (s.sp - 96#64 - 96#64) 96 = Region.mk (s.sp - 192#64) 96
    rw [BitVec.sub_sub]
    rfl
  have output : Discv5.Action.ARM64.output u = (actionBytes s).base := by
    change Discv5.Action.ARM64.output u = Discv5.Action.ARM64.output s
    unfold Discv5.Action.ARM64.output
    rw [buffer, used]
  have exactSize : Discv5.Action.ARM64.size u = (length (cachedLength s)) := request_size entry
  have exactKind : Discv5.Action.ARM64.kind u = kind := rfl
  have count : Discv5.Action.ARM64.countField u = (usedWord s).base := by
    change Discv5.Action.ARM64.buffer u + 16#64 = Discv5.Action.ARM64.buffer s + 16#64
    rw [buffer]
  change Discv5.Action.ARM64.Result u t at result
  unfold Discv5.Action.ARM64.Result at result
  rw [capacity, used, exactSize, exactKind] at result
  by_cases fits : Fits s
  · rw [Action.reference_fits fits] at result
    have count_span : ∀ a, (usedWord s).Contains a → (Discv5.Action.ARM64.loan s).Contains a := by
      intro a h
      have usedFits := entry.usedFits
      have header : 24 ≤ actual := by unfold Action.bufferHeader at usedFits; omega
      have noWrap : (Discv5.Action.ARM64.buffer s).toNat + 16 < 2^64 := by
        have bound := entry.bufferValid
        change (Discv5.Action.ARM64.buffer s).toNat + actual ≤ 2^64 at bound
        omega
      change (Discv5.Action.ARM64.buffer s + 16#64).toNat ≤ a.toNat ∧
        a.toNat < (Discv5.Action.ARM64.buffer s + 16#64).toNat + 8 at h
      rw [BitVec.toNat_add_of_lt noWrap] at h
      change (Discv5.Action.ARM64.buffer s).toNat + 16 ≤ a.toNat ∧ a.toNat < (Discv5.Action.ARM64.buffer s).toNat + 16 + 8 at h
      change (Discv5.Action.ARM64.buffer s).toNat ≤ a.toNat ∧
        a.toNat < (Discv5.Action.ARM64.buffer s).toNat + Discv5.Action.ARM64.capacity s
      rw [entry.sizeHeader]
      omega
    have stable : ∀ a, ¬(actionStack s).Contains a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        t.mem.cells a = (spilled s).cells a := by
      intro a stack output' count'
      have written : ¬ Discv5.Action.ARM64.WrittenByAppend u a := by
        unfold Discv5.Action.ARM64.WrittenByAppend
        rw [count, output, exactSize]
        exact fun which => which.elim count' output'
      have outside : ¬(Discv5.Action.ARM64.frame u).Contains a := by rwa [exactFrame]
      have stable := result.2.2.2 a outside written
      change t.mem.cells a = (actionEntryState s).mem.cells a at stable
      rw [action_memory] at stable
      exact stable
    refine ⟨⟨perms, ?_⟩, ?_⟩
    · intro a noStack noLoan
      exact stable a noStack (fun h => noLoan (action_inside_loan entry fits a h)) (fun h => noLoan (count_span a h))
    · rw [if_pos fits]
      refine ⟨result.1.trans output, ?_, ?_, stable⟩
      · rw [← count]
        exact result.2.1
      · rw [← output]
        exact result.2.2.1
  · rw [Action.reference_short (Nat.lt_of_not_ge fits)] at result
    have stable : ∀ a, ¬(actionStack s).Contains a → t.mem.cells a = (spilled s).cells a := by
      intro a outside
      have stable := result.2 a (exactFrame.symm ▸ outside)
      change t.mem.cells a = (actionEntryState s).mem.cells a at stable
      rw [action_memory] at stable
      exact stable
    refine ⟨⟨perms, fun a h _ => stable a h⟩, ?_⟩
    simpa only [if_neg fits] using And.intro result.1 stable

end Discv5.EmitRecord.ARM64
