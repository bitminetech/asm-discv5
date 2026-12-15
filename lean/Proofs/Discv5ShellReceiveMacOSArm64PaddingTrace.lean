import Proofs.Discv5ShellReceiveMacOSArm64PadRun

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)

def padSlot (i : Fin 4) : Slot := ⟨205 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

private theorem pad_slot_decode (i : Fin 4) :
    decode Linked.words[(padSlot i).val] = some (paddingInstructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨n, hn⟩ := i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel +revert

def padEnd (s : State) (n : Nat) : State :=
  (paddingPath n).foldl (fun t i => padProgram.evalInst i t) s

/-- A padding iteration can write only the byte at the current cursor. -/
def PaddingAccess (cursor : Address) (count : Nat) (o : Discv5.ShellSockaddr.ARM64.Observation) :=
  o.read = none ∧ (o.write = none ∨ ∃ i < count, o.write = some (cursor + BitVec.ofNat 64 i,1))

theorem PaddingAccess.next {cursor count o} (h : PaddingAccess (cursor+1) count o) :
    PaddingAccess cursor (count+1) o := by
  rcases h with ⟨rd,none|⟨i,hi,wr⟩⟩
  · exact ⟨rd,.inl none⟩
  refine ⟨rd,.inr ⟨1+i,by omega,?_⟩⟩
  rw [wr,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem padding_segment {base stop : Address} {s : State} (n : Nat)
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 205) (away : ∀ i : Fin 4, sitePC base (padSlot i).val ≠ stop)
    (ordered : (s.readReg64 (.gpr 11)).toNat = (s.readReg64 (.gpr 10)).toNat + n)
    (grant : ∀ i < n, s.mem.canWrite (s.readReg64 (.gpr 10) + BitVec.ofNat 64 i) 1 = true)
    (separate : ∀ k < n, ∀ slot : Slot,
      Apart (s.readReg64 (.gpr 10) + BitVec.ofNat 64 k) (sitePC base slot.val) 4) :
    ∃ trace, trace.length = 4 * n + 2 ∧
      (∀ o ∈ trace, PaddingAccess (s.readReg64 (.gpr 10)) n o) ∧ Segment base stop s trace (padEnd s n) ∧
      Loaded Linked.words base (padEnd s n).mem := by
  induction n generalizing s with
  | zero =>
    have first := linked_step (s := s) image running (pc ▸ away 0) (padSlot 0) pc
      (pad_slot_decode 0)
    have cmp : (linkedProgram base).evalInst paddingInstructions[0] s = comparison s :=
      Discv5.Action.ARM64.compare_gpr base s (.gpr 10) (.gpr 11)
    have atBranch : (comparison s).pc = sitePC base (padSlot 1).val := by
      change s.pc + 4 = _
      rw [pc]
      simp [padSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    have second := linked_step (s := comparison s) image running (atBranch ▸ away 1)
      (padSlot 1) atBranch (pad_slot_decode 1)
    have takeBranch := padding_comparison s
    rw [if_pos (by omega)] at takeBranch
    have link : (linkedProgram base).evalInst paddingInstructions[1] (comparison s) =
        padEnd s 0 := by
      change padProgram.evalInst paddingInstructions[1] (comparison s) =
        padProgram.evalInst paddingInstructions[1] (padProgram.evalInst paddingInstructions[0] s)
      rw [show padProgram.evalInst paddingInstructions[0] s = comparison s from
        Discv5.Action.ARM64.compare_gpr Linked.base s (.gpr 10) (.gpr 11)]
    have preserved : (padEnd s 0).mem = s.mem := by
      change (padProgram.evalInst paddingInstructions[1]!
        (padProgram.evalInst paddingInstructions[0]! s)).mem = _
      rw [takeBranch]
      rfl
    have step₀ := Eq.mp (congrArg (Segment base stop s _) cmp) first
    have step₁ := Eq.mp (congrArg (Segment base stop (comparison s) _) link) second
    refine ⟨_, rfl, ?_, step₀.append step₁, preserved ▸ image⟩
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with rfl|rfl <;> exact ⟨rfl,.inl rfl⟩
  | succ n ih =>
    have first := linked_step (s := s) image running (pc ▸ away 0) (padSlot 0) pc
      (pad_slot_decode 0)
    have cmp : (linkedProgram base).evalInst paddingInstructions[0] s = comparison s :=
      Discv5.Action.ARM64.compare_gpr base s (.gpr 10) (.gpr 11)
    have atBranch : (comparison s).pc = sitePC base (padSlot 1).val := by
      change s.pc + 4 = _
      rw [pc]
      simp [padSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    have second := linked_step (s := comparison s) image running (atBranch ▸ away 1)
      (padSlot 1) atBranch (pad_slot_decode 1)
    let compared := (comparison s).setPC (s.pc + 8)
    have branchEval := padding_comparison s
    rw [if_neg (by omega)] at branchEval
    have branch : (linkedProgram base).evalInst paddingInstructions[1] (comparison s) = compared := by
      change padProgram.evalInst paddingInstructions[1]! (comparison s) = _
      rw [← (show padProgram.evalInst paddingInstructions[0]! s = comparison s from
        Discv5.Action.ARM64.compare_gpr Linked.base s (.gpr 10) (.gpr 11))]
      exact branchEval
    have atStore : compared.pc = sitePC base (padSlot 2).val := by
      change s.pc + 8 = _
      rw [pc]
      simp [padSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    have toWrite : compared.mem.canWrite (compared.readReg64 (.gpr 10)) 1 = true := by
      have firstByte := grant 0 (by omega)
      change s.mem.canWrite (s.readReg64 (.gpr 10) + 0#64) 1 = true at firstByte
      rwa [BitVec.add_zero] at firstByte
    have store : (linkedProgram base).evalInst paddingInstructions[2] compared = paddingWrite compared := by
      change (if !(compared.mem.canWrite (compared.readReg64 (.gpr 10)) 1) then _ else _) = _
      rw [toWrite]
      rfl
    have third := linked_step (s := compared) image running (atStore ▸ away 2)
      (padSlot 2) atStore (pad_slot_decode 2)
    have storeImage : Loaded Linked.words base (paddingWrite compared).mem := by
      have outside := separate 0 (by omega)
      change ∀ i : Slot, Apart (s.readReg64 (.gpr 10) + 0#64) (sitePC base i.val) 4 at outside
      simp only [BitVec.add_zero] at outside
      exact image_after_peer image _ 0 outside
    have atBack : (paddingWrite compared).pc = sitePC base (padSlot 3).val := by
      change s.pc + 8#64 + 4#64 = _
      rw [pc]
      simp [padSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
      rfl
    have fourth := linked_step (s := paddingWrite compared) storeImage running (atBack ▸ away 3)
      (padSlot 3) atBack (pad_slot_decode 3)
    let again := (paddingWrite compared).setPC s.pc
    have back : (linkedProgram base).evalInst paddingInstructions[3] (paddingWrite compared) = again := by
      change (paddingWrite compared).setPC (s.pc + 8#64 + 4#64 + -12#64) = _
      simp [again, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
    have nextStart : again.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) + 1 := rfl
    have nextStop : again.readReg64 (.gpr 11) = s.readReg64 (.gpr 11) := rfl
    have nextOrdered : (again.readReg64 (.gpr 11)).toNat = (again.readReg64 (.gpr 10)).toNat + n := by
      rw [nextStart, nextStop, BitVec.toNat_add]
      have room := (s.readReg64 (.gpr 11)).isLt
      change (s.readReg64 (.gpr 11)).toNat = (((s.readReg64 (.gpr 10)).toNat + 1) % 2^64) + n
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have nextGrant (i : Nat) (fits : i < n) :
        again.mem.canWrite (again.readReg64 (.gpr 10) + BitVec.ofNat 64 i) 1 = true := by
      rw [nextStart, BitVec.add_assoc]
      change (s.mem.write8 (s.readReg64 (.gpr 10)) 0).canWrite
        (s.readReg64 (.gpr 10) + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) 1 = true
      rw [← BitVec.ofNat_add, Nat.add_comm 1 i]
      exact (patch_allPerm _ _ _ _ _ _).trans (grant (i + 1) (by omega))
    have nextSeparate (i : Nat) (fits : i < n) (slot : Slot) :
        Apart (again.readReg64 (.gpr 10) + BitVec.ofNat 64 i) (sitePC base slot.val) 4 := by
      rw [nextStart, BitVec.add_assoc]
      change Apart (s.readReg64 (.gpr 10) + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
        (sitePC base slot.val) 4
      rw [← BitVec.ofNat_add, Nat.add_comm 1 i]
      exact separate (i + 1) (by omega) slot
    obtain ⟨trace, count, safe, tail, finalImage⟩ := ih (s := again) storeImage running pc nextOrdered
      nextGrant nextSeparate
    have step₀ := Eq.mp (congrArg (Segment base stop s _) cmp) first
    have step₁ := Eq.mp (congrArg (Segment base stop (comparison s) _) branch) second
    have step₂ := Eq.mp (congrArg (Segment base stop compared _) store) third
    have step₃ := Eq.mp (congrArg (Segment base stop (paddingWrite compared) _) back) fourth
    have eval : padEnd s (n + 1) = padEnd again n := by
      unfold padEnd
      rw [paddingPath, List.foldl_append]
      congr 1
      change padProgram.evalInst paddingInstructions[3] (padProgram.evalInst paddingInstructions[2]
        (padProgram.evalInst paddingInstructions[1] (padProgram.evalInst paddingInstructions[0] s))) = again
      rw [show padProgram.evalInst paddingInstructions[0] s = comparison s from cmp]
      rw [show padProgram.evalInst paddingInstructions[1] (comparison s) = compared from branch]
      rw [show padProgram.evalInst paddingInstructions[2] compared = paddingWrite compared from store]
      exact back
    rw [eval]
    refine ⟨_, ?_, ?_, step₀.append (step₁.append (step₂.append (step₃.append tail))), finalImage⟩
    · simp [count]
      omega
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rest
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inl rfl⟩
    · refine ⟨rfl,.inr ⟨0,by omega,?_⟩⟩
      rw [BitVec.add_zero]
      rfl
    · exact ⟨rfl,.inl rfl⟩
    exact (safe o rest).next

end Discv5.ShellReceive.MacOS.ARM64
