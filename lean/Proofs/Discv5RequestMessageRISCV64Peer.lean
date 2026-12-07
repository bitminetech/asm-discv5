import Proofs.Discv5RequestMessageRISCV64Public
import Proofs.Discv5RequestMessageRISCV64FinishAccess

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_outside)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem peer_agree (s : Machine) (writes : List (Address × BitVec 8)) (a : Address)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyWrites s writes).mem[a.toNat]? = s.mem[a.toNat]? := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    exact (ih (patchRAM s w.1 w.2) (fun x h => apart x (List.mem_cons_of_mem _ h))).trans
      (patchRAM_outside _ _ _ _ (fun eq => apart w List.mem_cons_self (BitVec.eq_of_toNat_eq eq)))

private theorem peer_regs (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchRAM s w.1 w.2)

theorem peer_inputs {p : Placement} {s : Machine} {base : Address} {writes : List (Address × BitVec 8)}
    (entry : Entry p s base) (peers : PeerWrites p s base writes) :
    SamePublic p s (applyWrites s writes) ∧ requestIdValue p s = requestIdValue p (applyWrites s writes) := by
  let next := applyWrites s writes
  have regs : next.regs = s.regs := peer_regs s writes
  have scratchEq : scratch next = scratch s := by unfold scratch; rw [regs]
  have reqEq : request next = request s := by unfold request; rw [regs]
  have stackEq : stackPointer next = stackPointer s := by unfold stackPointer; rw [regs]
  have linkEq : link next = link s := by unfold link; rw [regs]
  have byte {address : Address} (inside : inRegion (inputs p s) address) :
      (view p next).byteAt address = (view p s).byteAt address := by
    obtain ⟨r, member, hit⟩ := inside
    have belongs : inRegion ((code base ++ inputs p s) ++ owned s) address :=
      ⟨r, List.mem_append_left _ (List.mem_append_right _ member), hit⟩
    have same := peer_agree s writes (p.physical address) (fun w seen => (peers w seen).2 address belongs)
    exact congrArg (fun a : Option (BitVec 8) => a.getD 0) same
  have mapped {address : Address} {n : Nat} (loan : ∃ r ∈ inputs p s, Span r address n) :
      mappedBytes (view p next) address n = mappedBytes (view p s) address n := by
    obtain ⟨r, member, span⟩ := loan
    apply mapped_read_equal
    intro i fit
    exact byte ⟨r, member, span i fit⟩
  have ctxEq : context p next = context p s := by
    unfold context
    rw [scratchEq]
    exact mapped ⟨stateLoan s, by simp [inputs], scratch_slot entry⟩
  have seqEq : sequence p next = sequence p s := by
    unfold sequence
    rw [ctxEq]
    exact mapped ⟨sequenceLoan p s, by simp [inputs], sequence_slot entry⟩
  have id : requestIdValue p next = requestIdValue p s := by
    unfold requestIdValue
    rw [reqEq]
    exact mapped ⟨requestLoan s, by simp [inputs], request_span entry (by decide)⟩
  have typeEq : requestType p next = requestType p s := by
    unfold requestType
    rw [reqEq]
    have span := request_span entry (offset := 125) (width := 1) (by decide)
    have hit : (requestLoan s).Contains (request s + 125#64) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
    exact byte ⟨requestLoan s, by simp [inputs], hit⟩
  have countEq : distanceCount p next = distanceCount p s := by
    unfold distanceCount
    rw [reqEq]
    have span := request_span entry (offset := 136) (width := 1) (by decide)
    have hit : (requestLoan s).Contains (request s + 136#64) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
    rw [byte ⟨requestLoan s, by simp [inputs], hit⟩]
  refine ⟨⟨scratchEq.symm, reqEq.symm, stackEq.symm, linkEq.symm, typeEq.symm, ctxEq.symm, seqEq.symm, ?_⟩, id.symm⟩
  intro nonPing
  have small := entry.distanceFits nonPing
  unfold distances
  rw [countEq]
  apply List.map_congr_left
  intro n listed
  have fit := List.mem_range.mp listed
  symm
  unfold distanceWord distanceAddress
  rw [reqEq]
  exact mapped ⟨requestLoan s, by simp [inputs], request_span entry (by omega)⟩

theorem trace_peer_disjoint {p : Placement} {s : Machine} {base : Address} {trace : List Access}
    (safe : TraceGranted p s base trace) {writes : List (Address × BitVec 8)}
    (peer : PeerWrites p s base writes) :
    ∀ e ∈ trace, ∀ w ∈ writes,
      (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ w.1) ∧
      (∀ a n, e.read = some (a, n) → ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1) ∧
      (∀ a n, e.write = some (a, n) → ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1) := by
  intro e events w writes
  have outside := (peer w writes).2
  obtain ⟨_, fetch, read, write⟩ := safe e events
  refine ⟨?_, ?_, ?_⟩
  · intro f present i bound
    obtain ⟨r, listed, hit⟩ := (fetch f present i bound).1
    exact outside _ ⟨r, List.mem_append_left _ (List.mem_append_left _ listed), hit⟩
  · intro a n access i bound
    obtain ⟨r, listed, hit⟩ := (read a n access i bound).1
    rcases List.mem_append.mp listed with input | owned
    · exact outside _ ⟨r, List.mem_append_left _ (List.mem_append_right _ input), hit⟩
    · exact outside _ ⟨r, List.mem_append_right _ owned, hit⟩
  · intro a n access i bound
    obtain ⟨r, listed, hit⟩ := (write a n access i bound).1
    exact outside _ ⟨r, List.mem_append_right _ listed, hit⟩

end Discv5.RequestMessage.RISCV64
