import Proofs.Discv5MsgFinishRISCV64Run

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_outside)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem slots_public {a b : Machine} (same : PublicEq a b) (i : Nat) :
    spillSlot a i = spillSlot b i := by
  change stackPointer a - 112#64 + BitVec.ofNat 64 (8 * i) =
    stackPointer b - 112#64 + BitVec.ofNat 64 (8 * i)
  rw [same.sp]

theorem dst_public {a b : Machine} (same : PublicEq a b) : destination a = destination b :=
  congrArg (· + BitVec.ofNat 64 messageOffset) same.scratch

theorem src_public {a b : Machine} (same : PublicEq a b) : source a = source b :=
  congrArg (· + BitVec.ofNat 64 payloadOffset) same.scratch

private theorem prepare_public {a b : Machine} (same : PublicEq a b) (base : Address) :
    prepareTrace base a = prepareTrace base b := by
  have spills (n : Nat) (fit : n ≤ 13) : spillsTrace a base n fit = spillsTrace b base n fit := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold spillsTrace
      rw [ih (by omega), slots_public same]
  rw [prepareTrace, prepareTrace, spills 13 (by decide)]
  simp only [typeAddress, dst_public same]

private theorem exit_public {a b : Machine} (same : PublicEq a b) (base : Address) :
    exitTrace a base = exitTrace b base := by
  unfold exitTrace
  congr 1
  unfold restoreTrace
  apply List.map_congr_left
  intro i _
  rw [slots_public same]

private theorem header_public {p : Placement} {base : Address} {a b left right : Machine}
    (same : PublicEq a b) (lc : HeaderReady p a left base) (rc : HeaderReady p b right base) :
    RLPHeader.RISCV64.SamePublic (headerChild base left) (headerChild base right) := by
  obtain ⟨ld, ln, lt⟩ := header_registers lc
  obtain ⟨rd, rn, rt⟩ := header_registers rc
  have stackEq : (stack a).base = (stack b).base := by
    change stackPointer a - 112#64 = stackPointer b - 112#64
    rw [same.sp]
  have destEq : headerAddress a = headerAddress b := by
    unfold headerAddress
    rw [dst_public same]
  change ((((headerChild base left).regs.get? .x10).getD 0) = (((headerChild base right).regs.get? .x10).getD 0)) ∧
    ((((headerChild base left).regs.get? .x11).getD 0) = (((headerChild base right).regs.get? .x11).getD 0)) ∧
    ((((headerChild base left).regs.get? .x12).getD 0) = (((headerChild base right).regs.get? .x12).getD 0)) ∧
    ((((headerChild base left).regs.get? .x1).getD 0) = (((headerChild base right).regs.get? .x1).getD 0)) ∧
    (headerChild base left).regs.get? .x2 = (headerChild base right).regs.get? .x2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ld, rd, destEq]
  · rw [ln, rn, same.length]
  · rw [lt, rt]
  · simp (config := {decide := true}) only [headerChild, childState, read_put_other, read_put, Option.getD_some]
  · simp (config := {decide := true}) only [headerChild, childState, prepared, read_put_other,
      lc.cursor.stack, rc.cursor.stack, stackEq]

theorem public_trace (head : CheckedHeader) {p : Placement} {base : Address} {a b af bf : Machine} {ta tb : List Access}
    (same : PublicEq a b) (left : Execution p a af base ta) (right : Execution p b bf base tb) :
    ta = tb := by
  obtain ⟨au, av, ax, ar, ae, ad, rfl⟩ := left.headerRun
  obtain ⟨bu, bv, bx, br, be, bd, rfl⟩ := right.headerRun
  have child := head.publicTrace (headerLayout p) (headerTarget base) (headerChild base au) (headerChild base bu)
    av bv ax bx ae be (header_public same ar br) ad bd
  simp only [fullTrace, prepare_public same, exit_public same, child, countTrace, canonicalCopyTrace, payloadAddress,
    headerAddress, dst_public same, src_public same, same.length]

theorem output_public {p : Placement} {a b : Machine} (same : PublicEq a b)
    (tag : (kind a).truncate 8 = (kind b).truncate 8) (copied : payload p a = payload p b) :
    destination a = destination b ∧ (output a).size = (output b).size ∧ encoded p a = encoded p b := by
  refine ⟨dst_public same, by simp only [output, same.length], ?_⟩
  unfold encoded reference body
  rw [tag, copied]

private theorem applies_outside (s : Machine) (changes : List (Address × BitVec 8)) (address : Address)
    (apart : ∀ w ∈ changes, address ≠ w.1) :
    (applyWrites s changes).mem[address.toNat]? = s.mem[address.toNat]? := by
  induction changes generalizing s with
  | nil => rfl
  | cons pair tail ih =>
    change (applyWrites (patchRAM s pair.1 pair.2) tail).mem[address.toNat]? = s.mem[address.toNat]?
    rw [ih _ (fun w h => apart w (List.mem_cons_of_mem _ h))]
    exact patchRAM_outside _ _ _ _ (fun same => apart pair List.mem_cons_self (BitVec.eq_of_toNat_eq same))

private theorem applies_registers (s : Machine) (changes : List (Address × BitVec 8)) :
    (applyWrites s changes).regs = s.regs := by
  induction changes generalizing s with
  | nil => rfl
  | cons pair tail ih => exact ih (patchRAM s pair.1 pair.2)

theorem peer_input {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {changes : List (Address × BitVec 8)} (peers : PeerWrites p s base changes) :
    let u := applyWrites s changes
    PublicEq s u ∧ (kind s).truncate 8 = (kind u).truncate 8 ∧ payload p s = payload p u := by
  let u := applyWrites s changes
  change PublicEq s u ∧ (kind s).truncate 8 = (kind u).truncate 8 ∧ payload p s = payload p u
  have regs : u.regs = s.regs := applies_registers s changes
  have sr : source s = source u := by simp only [source, scratch, regs]
  have ln : length s = length u := by simp only [length, regs, ← sr]
  refine ⟨⟨by simp only [stackPointer, regs], by simp only [scratch, regs],
    by simp only [link, regs], ln⟩, by simp only [kind, regs], ?_⟩
  unfold payload
  rw [← sr, ← ln]
  apply input_bytes_agree
  intro i hi
  have inside := region_contains_offset (input s) entry.sourceValid i hi
  exact (applies_outside s changes _ (fun w listed => (peers w listed).2 _ (.inr (.inl inside)))).symm

theorem peer_safe {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (run : Execution p s t base trace) (peer : Address) (except : Independent p s base peer) :
    (∀ ev ∈ trace, (∀ f ∈ ev.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.read = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.write = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer)) ∧
    t.mem[peer.toNat]? = s.mem[peer.toNat]? := by
  refine ⟨?_, run.frame.outside peer ?_⟩
  · intro e listed
    obtain ⟨fetch, read, write⟩ := run.granted e listed
    refine ⟨?_, ?_, ?_⟩
    · intro f isFetch i hi
      exact except.2 _ (.inl ((fetch f isFetch).2 i hi).1)
    · intro a width isRead i hi
      rcases (read a width isRead i hi).1 with data | frame
      · exact except.2 _ (.inr (.inl data))
      · exact except.2 _ (.inr (.inr (.inl frame)))
    · intro a width isWrite i hi
      rcases (write a width isWrite i hi).1 with output | frame
      · exact except.2 _ (.inr (.inr (.inr output)))
      · exact except.2 _ (.inr (.inr (.inl frame)))
  · rintro ⟨a, owns, equal⟩
    exact except.2 _ (.inr (.inr owns)) equal.symm

end Discv5.MsgFinish.RISCV64
