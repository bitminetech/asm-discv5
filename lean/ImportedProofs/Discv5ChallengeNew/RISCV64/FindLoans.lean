import ImportedProofs.Discv5ChallengeNew.RISCV64.FindPeer
import ImportedProofs.Discv5ChallengeNew.RISCV64.ParentStages

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.NodeFind.RISCV64
  (Protected InputCode InputData DataBytes contextLoan context statePointer tableLoan table needleLoan
    stack stackPointer callerCode calleeCode)
open Discv5.NodeFind (slotCount slotSize)

theorem find_state_pointer {layout ordinary p linked s initial m current}
    (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (scratch : Discv5.NodeFind.RISCV64.scratch m = s.reg 10) :
    statePointer p m = cpuRoot s := by
  have visibility (i : Nat) (fits : i < 8) :
      InLoans (readLoans linked s) (s.reg 10 + 8#64 + BitVec.ofNat 64 i) := by
    exact loanAt (r := rootLoan s) (by simp [readLoans, dataLoans])
      (entry.inputFits (rootLoan s) (by simp [dataLoans])) (i := i) fits
  unfold statePointer context
  rw [scratch, mapped_word_eq state entry.mapping _ (fun i hi =>
    entry.observes _ (let ⟨r, mem, cell⟩ := visibility i hi
                     ⟨r, List.mem_append_left _ mem, cell⟩))]
  unfold cpuRoot
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro i
  exact resources.readOnly _ (visibility i.val i.isLt)

theorem find_protected_from_caller {p : Discv5.Bucket.RISCV64.Placement} {linked s m}
    (scratch : Discv5.NodeFind.RISCV64.scratch m = s.reg 10)
    (right : Discv5.NodeFind.RISCV64.needle m = s.reg 10 + 176#64)
    (root : statePointer p m = cpuRoot s)
    (stackGranted : ∀ a, (stack m).Contains a → (wholeStack s).Contains a)
    {a : Addr} (held : Protected p m (nodeFindBase (wrappedAddress linked)) a) :
    protectedAddress linked s a := by
  have code (r : Discv5.Baseline.Region) (member : r ∈ codeLoans linked) (inside : r.Contains a) :
      protectedAddress linked s a :=
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member)), inside⟩
  have read (r : Discv5.Baseline.Region) (member : r ∈ dataLoans linked s) (inside : r.Contains a) :
      protectedAddress linked s a :=
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member)), inside⟩
  rcases held with (caller | callee) | ((context | nodes | needle) | saved)
  · exact code _ (by simp [codeLoans]) caller
  · exact code _ (by simp [codeLoans]) callee
  · apply read (rootLoan s) (by simp [dataLoans])
    simpa [contextLoan, Discv5.NodeFind.RISCV64.context, scratch, rootLoan] using context
  · apply read (nodeTable s) (by simp [dataLoans])
    simpa [tableLoan, table, root, nodeTable, cpuTable,
      Discv5.NodeFind.nodesOffset] using nodes
  · apply read (senderLoan s) (by simp [dataLoans])
    simpa [needleLoan, right, senderLoan, Discv5.NodeFind.identifierSize] using needle
  · exact ⟨wholeStack s, List.mem_append_right _ (by simp [writeLoans]), stackGranted a saved⟩

theorem find_stack_from_caller {m : RegisterMachine} {s : CPU}
    (depth : 800 ≤ (s.reg 2).toNat) (sp : stackPointer m = frame s) (a : Addr)
    (saved : (stack m).Contains a) : (wholeStack s).Contains a := by
  have calleeBase : stackPointer m - 112#64 = s.reg 2 - 224#64 := by
    rw [sp, frame]
    have foldShift (word : BitVec 64) : word + (-112#64) - 112#64 = word - 224#64 := by bv_decide
    exact foldShift _
  change (stackPointer m - 112#64).toNat ≤ a.toNat ∧
    a.toNat < (stackPointer m - 112#64).toNat + 112 at saved
  change (s.reg 2 - 800#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 2 - 800#64).toNat + 800
  rw [calleeBase, BitVec.toNat_sub_of_le (show (224#64 : Addr).toNat ≤ (s.reg 2).toNat by
    change 224 ≤ (s.reg 2).toNat; omega)] at saved
  rw [BitVec.toNat_sub_of_le depth]
  change (s.reg 2).toNat - 224 ≤ a.toNat ∧ a.toNat < (s.reg 2).toNat - 224 + 112 at saved
  change (s.reg 2).toNat - 800 ≤ a.toNat ∧ a.toNat < (s.reg 2).toNat - 800 + 800
  omega

theorem find_grant_from_caller {layout ordinary p linked s initial m}
    (entry : Entry layout ordinary p linked s initial)
    (callee : Discv5.NodeFind.RISCV64.Entry p m (nodeFindBase (wrappedAddress linked)))
    (sp : stackPointer m = frame s) :
    FindGrant layout p (nodeFindBase (wrappedAddress linked)) m := by
  refine ⟨callee, entry.mapping, ?_⟩
  rintro a ⟨v, stackRegion, mapped⟩
  rw [mapped, entry.mapping]
  exact entry.owned v
    ⟨wholeStack s, by simp [writeLoans], find_stack_from_caller entry.stackDepth sp v stackRegion⟩

theorem find_search_inputs {layout ordinary p linked s initial m current}
    (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (scratch : Discv5.NodeFind.RISCV64.scratch m = s.reg 10)
    (right : Discv5.NodeFind.RISCV64.needle m = s.reg 10 + 176#64) :
    table p m = cpuTable s ∧
    (∀ i < 32, Discv5.NodeFind.RISCV64.request p m i = senderBytes s i) ∧
    (∀ i < slotCount, (Discv5.NodeFind.RISCV64.slotData p m i).marker = ((cpuInput s).nodes i).marker) ∧
    (∀ i < slotCount, ∀ j < 32,
      (Discv5.NodeFind.RISCV64.slotData p m i).identifier j = ((cpuInput s).nodes i).identifier j) := by
  have root := find_state_pointer entry state resources scratch
  have tableBase : table p m = cpuTable s := by
    simp [table, root, cpuTable, Discv5.NodeFind.nodesOffset]
  have borrow (span : Discv5.Baseline.Region) (member : span ∈ dataLoans linked s) {i : Nat}
      (inside : i < span.size) :
      (Discv5.Bucket.RISCV64.view p m).byteAt (span.base + BitVec.ofNat 64 i) =
        s.mem.read8 (span.base + BitVec.ofNat 64 i) := by
    have loan := loanAt (r := span) (spans := readLoans linked s) (by simp [readLoans, member])
      (entry.inputFits span member) inside
    have observed := entry.observes _ (by
      obtain ⟨r, present, cell⟩ := loan
      exact ⟨r, List.mem_append_left _ present, cell⟩)
    exact ((native_inputs state entry.mapping).2.2 _ observed).trans (resources.readOnly _ loan)
  have tableCell (i offset : Nat) (slotBound : i < slotCount) (offsetBound : offset < slotSize) :
      (Discv5.Bucket.RISCV64.view p m).byteAt (cpuNode s i + BitVec.ofNat 64 offset) =
        s.mem.read8 (cpuNode s i + BitVec.ofNat 64 offset) := by
    have offsetWithin : i * slotSize + offset < slotCount * slotSize := by
      unfold slotCount slotSize at *
      omega
    have atTable := borrow (nodeTable s) (by simp [dataLoans]) offsetWithin
    simpa only [nodeTable, cpuNode, Discv5.NodeFind.RISCV64.slotAddress,
      BitVec.add_assoc, BitVec.ofNat_add] using atTable
  refine ⟨tableBase, ?_, ?_, ?_⟩
  · intro i fits
    simp only [Discv5.NodeFind.RISCV64.request, right, senderBytes, dif_pos fits, cpuInput]
    exact borrow (senderLoan s) (by simp [dataLoans]) fits
  · intro i fit
    simpa only [Discv5.NodeFind.RISCV64.slotData, tableBase, cpuInput, cpuNode] using
      tableCell i 104 fit (by decide +kernel)
  · intro i fit j within
    have jFit : j < slotSize := by unfold slotSize; omega
    simpa only [Discv5.NodeFind.RISCV64.slotData, tableBase, cpuInput, cpuNode, BitVec.add_zero] using
      tableCell i j fit jFit

theorem find_output_projection {layout ordinary p linked s initial m current}
    (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (scratch : Discv5.NodeFind.RISCV64.scratch m = s.reg 10)
    (right : Discv5.NodeFind.RISCV64.needle m = s.reg 10 + 176#64) :
    Discv5.NodeFind.RISCV64.resultAddress p m = ((selected s).map (cpuNode s)).getD 0#64 := by
  obtain ⟨base, bytes, markers, identifiers⟩ := find_search_inputs entry state resources scratch right
  exact result_eq base bytes markers identifiers

end Discv5.ChallengeNew.RISCV64
