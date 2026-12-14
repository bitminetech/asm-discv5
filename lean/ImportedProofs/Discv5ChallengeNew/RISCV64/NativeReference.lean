import ImportedProofs.Discv5ChallengeNew.RISCV64.WholeRun

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

open Discv5.NodeFind (slotCount slotSize)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem Entry.observedRead (entry : Entry layout ordinary p linked s initial)
    {a : Addr} (loan : InLoans (readLoans linked s) a) : layout.observed a := by
  obtain ⟨r, member, hit⟩ := loan
  exact entry.observes _ ⟨r, List.mem_append_left _ member, hit⟩

theorem Entry.observedWrite (entry : Entry layout ordinary p linked s initial)
    {a : Addr} (loan : InLoans (writeLoans s) a) : layout.observed a := by
  obtain ⟨r, member, hit⟩ := loan
  exact entry.observes _ ⟨r, List.mem_append_right _ member, hit⟩

theorem Entry.data (entry : Entry layout ordinary p linked s initial)
    (span : Region) (member : span ∈ dataLoans linked s) {i : Nat} (inside : i < span.size) :
    layout.observed (span.base + BitVec.ofNat 64 i) :=
  entry.observedRead (loanAt (r := span) (by simp [readLoans, member]) (entry.inputFits span member) inside)

theorem Entry.borrow (entry : Entry layout ordinary p linked s initial)
    (span : Region) (member : span ∈ dataLoans linked s) {i : Nat} (inside : i < span.size) :
    (view p initial).byteAt (span.base + BitVec.ofNat 64 i) = s.mem.read8 (span.base + BitVec.ofNat 64 i) :=
  (native_inputs entry.native entry.mapping).2.2 _ (entry.data _ member inside)

theorem Entry.rootEq (entry : Entry layout ordinary p linked s initial) : root p initial = cpuRoot s :=
  native_root entry.native entry.mapping (fun _ hi => entry.data (rootLoan s) (by simp [dataLoans]) hi)

theorem native_sequence (entry : Entry layout ordinary p linked s initial)
    (sender : (input p initial).sender = (cpuInput s).sender) :
    knownSequence (input p initial) = knownSequence (cpuInput s) := by
  have node (i : Nat) : nodeAddress p initial i = cpuNode s i := by
    rw [nodeAddress, tableAddress, entry.rootEq]
    rfl
  have cell (i offset : Nat) (slotBound : i < slotCount) (offsetBound : offset < slotSize) :
      (view p initial).byteAt (cpuNode s i + BitVec.ofNat 64 offset) =
        s.mem.read8 (cpuNode s i + BitVec.ofNat 64 offset) := by
    have offsetWithin : i * slotSize + offset < slotCount * slotSize := by
      unfold slotCount slotSize at *
      omega
    have fromTable := entry.borrow (nodeTable s) (by simp [dataLoans]) offsetWithin
    simpa only [nodeTable, cpuNode, slotAddress, BitVec.add_assoc, BitVec.ofNat_add] using fromTable
  have chosen : Discv5.NodeFind.reference (input p initial).nodes (senderBytes s) = selected s := by
    apply search_congr_borrowed (fun _ _ => rfl)
    · intro i hi
      simp only [input, cpuInput, node]
      exact cell i 104 hi (by decide)
    · intro i hi j hj
      simp only [input, cpuInput, node]
      exact cell i j hi (by unfold slotSize; omega)
    · exact Nat.le_refl _
  unfold knownSequence
  rw [sender]
  change ((Discv5.NodeFind.reference (input p initial).nodes (senderBytes s)).map
    (input p initial).sequence).getD _ = ((selected s).map (cpuInput s).sequence).getD _
  rw [chosen]
  cases eq : selected s with
  | none => rfl
  | some j =>
    change (input p initial).sequence j = (cpuInput s).sequence j
    simp only [input, cpuInput, node]
    exact mapped_word_eq entry.native entry.mapping _
      (fun _ hi => entry.observedRead (sequence_loan entry (selected_bound s eq) hi))

theorem native_reference (entry : Entry layout ordinary p linked s initial) :
    reference (input p initial) = reference (cpuInput s) := by
  have ptr := (native_inputs entry.native entry.mapping).1
  have sender : (input p initial).sender = (cpuInput s).sender := by
    funext i
    simp only [input, cpuInput, senderAddress, ptr]
    exact entry.borrow (senderLoan s) (by simp [dataLoans]) i.isLt
  have key : (input p initial).randomKey = (cpuInput s).randomKey := by
    funext i
    simp only [input, cpuInput, keyAddress, entry.rootEq]
    exact entry.borrow (randomKey s) (by simp [dataLoans]) i.isLt
  have count : (input p initial).randomCounter = (cpuInput s).randomCounter := by
    simp only [input, cpuInput, counterAddress, entry.rootEq]
    apply mapped_word_eq entry.native entry.mapping
    intro i hi
    exact entry.observedWrite ⟨counter s, by simp [writeLoans],
      region_contains_offset _ entry.counterFits i hi⟩
  apply reference_disclosure
  refine ⟨sender, ?_, ?_, ?_, native_sequence entry sender, ?_, ?_, count⟩
  · funext i
    simp only [input, cpuInput, endpointAddress, ptr]
    exact entry.borrow (endpointLoan s) (by simp [dataLoans]) i.isLt
  · simp only [input, cpuInput, clockAddress, ptr]
    exact mapped_word_eq entry.native entry.mapping _
      (fun _ hi => entry.data (clockLoan s) (by simp [dataLoans]) hi)
  · simp only [input, cpuInput, nonceAddress, ptr]
    apply congrArg (Vector.ofFn (n := 12))
    funext i
    exact congrArg UInt8.ofBitVec (entry.borrow (nonceLoan s) (by simp [dataLoans]) i.isLt)
  · rw [key, count]
  · rw [key, count]

end Discv5.ChallengeNew.RISCV64
