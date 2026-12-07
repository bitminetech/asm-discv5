import Proofs.Discv5ReqidOutRISCV64Run

noncomputable section

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

private theorem slots_public {p : Placement} {a b : Machine} (same : PublicEq p a b) (i : Nat) :
    spillSlot a i = spillSlot b i := by
  change stackPointer a - 112#64 + BitVec.ofNat 64 (8 * i) =
    stackPointer b - 112#64 + BitVec.ofNat 64 (8 * i)
  rw [same.sp]

private theorem prepare_public {p : Placement} {a b : Machine} (same : PublicEq p a b) (base : Address) :
    prepareTrace a base = prepareTrace b base := by
  have spills (n : Nat) (fit : n ≤ 13) : spillsTrace a base n fit = spillsTrace b base n fit := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold spillsTrace
      rw [ih (by omega), slots_public same]
  have lengthAddressEq : lengthAddress a = lengthAddress b :=
    congrArg (· + BitVec.ofNat 64 lengthOffset) same.scratch
  rw [prepareTrace, prepareTrace, spills 13 (by decide), lengthAddressEq]

private theorem exit_public {p : Placement} {a b : Machine} (same : PublicEq p a b) (base : Address) :
    exitTrace a base = exitTrace b base := by
  unfold exitTrace
  congr 1
  unfold restoreTrace
  apply List.map_congr_left
  intro i _
  rw [slots_public same]

private theorem child_public {p : Placement} {base : Address} {a b left right : Machine}
    (same : PublicEq p a b) (lc : Cursor p a base 20 left) (rc : Cursor p b base 20 right)
    (la : ChildArgs p a base left) (ra : ChildArgs p b base right) :
    RLPBytes.RISCV64.SamePublic (layout p) (childState base left) (childState base right) := by
  have destinationSame : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have sourceSame : source a = source b :=
    congrArg (· + BitVec.ofNat 64 sourceOffset) same.scratch
  have stack : (childState base left).regs.get? .x2 = (childState base right).regs.get? .x2 := by
    simp (config := {decide := true}) only [childState, prepared, read_put_other, lc.stack, rc.stack,
      stack, same.sp]
  have returnLink : RLPBytes.RISCV64.link (childState base left) =
      RLPBytes.RISCV64.link (childState base right) := by
    change ((childState base left).regs.get? .x1).getD 0 = ((childState base right).regs.get? .x1).getD 0
    simp (config := {decide := true}) only [childState, read_put_other, read_put, Option.getD_some]
  exact ⟨la.dest.trans (destinationSame.trans ra.dest.symm), la.source.trans (sourceSame.trans ra.source.symm),
    la.length.trans (same.length.trans ra.length.symm), la.bytes.trans (same.bytes.trans ra.bytes.symm),
    returnLink, stack⟩

theorem public_trace (callee : RLPBytes.RISCV64.EqualStatement) {p : Placement}
    {base : Address} {a b af bf : Machine} {ta tb : List Access}
    (same : PublicEq p a b) (left : Execution p a base af ta) (right : Execution p b base bf tb) :
    ta = tb := by
  obtain ⟨as, ae, atr, ac, _, aa, aEntry, aDone, aTrace⟩ := left.childTrace
  obtain ⟨bs, be, btr, bc, _, ba, bEntry, bDone, bTrace⟩ := right.childTrace
  have sameChild := callee.publicTrace (layout p) (target base) _ _ _ _ atr btr aEntry bEntry
    (child_public same ac bc aa ba) aDone bDone
  rw [aTrace, bTrace, prepare_public same, exit_public same, sameChild]

theorem peer_safe {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (run : Execution p s base t trace) (peer : Address) (except : Independent p s base peer) :
    (∀ ev ∈ trace, (∀ f ∈ ev.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.read = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.write = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer)) ∧
    t.mem[peer.toNat]? = s.mem[peer.toNat]? := by
  refine ⟨?_, physical_outside run ?_⟩
  · intro e listed
    obtain ⟨fetch, read, write⟩ := run.grants e listed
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
    exact except.2 _ (.inr (.inr (owns.elim Or.inr Or.inl))) equal

theorem disclosed {p : Placement} {base : Address} {a b af bf : Machine} {ta tb : List Access}
    (same : PublicEq p a b) (left : Execution p a base af ta) (right : Execution p b base bf tb) :
    af.regs.get? .x10 = bf.regs.get? .x10 ∧
      ∀ i < (encoded p a).length, (view p af).byteAt (destination a + BitVec.ofNat 64 i) =
        (view p bf).byteAt (destination b + BitVec.ofNat 64 i) := by
  have dest : destination a = destination b :=
    congrArg (· + BitVec.ofNat 64 destinationOffset) same.scratch
  have pointer : endPointer (destination a) (identifier p a) = endPointer (destination b) (identifier p b) := by
    rw [dest, same.bytes]
  have bytes : encoded p a = encoded p b := congrArg reference same.bytes
  refine ⟨left.pointer.trans ((congrArg some pointer).trans right.pointer.symm), ?_⟩
  intro i hi
  have inside : i < (encoded p b).length := by rwa [← bytes]
  rw [left.bytes i hi, right.bytes i inside, bytes]

end Discv5.ReqidOut.RISCV64
