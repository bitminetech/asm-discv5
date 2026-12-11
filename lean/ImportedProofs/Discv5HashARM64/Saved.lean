import ImportedProofs.Discv5HashARM64.Return

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_outside read64_eq_of_cells)

theorem saved_address (s : State) : stackInputAddress s + 336#64 = savedArea s := by
  simp [stackInputAddress, savedArea, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem saved_kept_after_copy {base target : Address} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    {a : Address} (inSave : (savedRegion s).Contains a) :
    copied.mem.cells a = (frameMem s 96#64).cells a := by
  have saveLower := inSave.1
  change (s.sp - BitVec.ofNat 64 96).toNat ≤ a.toNat at saveLower
  rw [stack_address entry.stack 96 (by decide)] at saveLower
  have fromHeader : ¬ (headerRegion s).Contains a := by
    intro h
    have upper := h.2
    change a.toNat < (s.sp - BitVec.ofNat 64 432).toNat + 24 at upper
    rw [stack_address entry.stack 432 (by decide)] at upper
    have := entry.stack.reserve
    omega
  have fromPayload : ¬ Discv5.Copy.ARM64.Within (stackPayloadAddress s) (count s) a := by
    intro h
    have inside := region_of_within (payloadRegion s) (payload_valid entry.stack entry.limit).1 h
    have upper := inside.2
    change a.toNat < (stackPayloadAddress s).toNat + count s at upper
    rw [header_address entry.stack] at upper
    change a.toNat < (s.sp - BitVec.ofNat 64 432).toNat + 24 + count s at upper
    rw [stack_address entry.stack 432 (by decide)] at upper
    have := entry.stack.reserve
    have fit := entry.limit
    change count s ≤ 304 at fit
    omega
  have safety := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (copy_entry entry) done).2.1
  rw [(safety a fromPayload), show (copyState s target).mem = (copyArguments s).mem from rfl,
    copyArguments_memory]
  exact writeWords_outside _ _ _ _ a
    (caller_outside_delta (headerRegion s) (stack_spot entry.stack 432 24 (by decide) (by decide)).1 a fromHeader)

theorem saved_after_child {base target : Address} {calls : CallWords} {s copied out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    (readable : ∀ p, (stackOwned s).Contains p → s.mem.canRead p 1 = true)
    (saved : ∀ p, (savedRegion s).Contains p → out.mem.cells p = copied.mem.cells p)
    (sp : out.sp = stackInputAddress s) :
    (∀ i < 12, out.mem.canRead (out.sp + BitVec.ofNat 64 (336 + 8*i)) 8 = true) ∧
      (∀ i < 12, out.mem.read64 (out.sp + BitVec.ofNat 64 (336 + 8*i)) =
        s.readReg64 (savedRegister i)) := by
  have ⟨valid, owned⟩ := stack_spot entry.stack 96 96 (by decide) (by decide)
  have fitAddress (i : Nat) : out.sp + BitVec.ofNat 64 (336 + 8*i) =
      savedArea s + BitVec.ofNat 64 (8*i) := by
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc, saved_address]
  have inside (i : Nat) (hi : i < 12) (j : Nat) (hj : j < 8) :
      (savedRegion s).Contains (savedArea s + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8*i+j < 96; omega)
  constructor
  · intro i hi
    rw [fitAddress]
    have onRange : CellsOnRange out.mem copied.mem (savedArea s + BitVec.ofNat 64 (8*i)) 8 :=
      fun j hj => saved _ (inside i hi j hj)
    rw [canRead_cells_eq _ _ _ _ onRange]
    apply after_copy_readable entry done
    exact caller_region_read s.mem (savedRegion s) valid (fun p hp => readable p (owned p hp))
      (8*i) 8 (by change 8*i+8 ≤ 96; omega)
  · intro i hi
    rw [fitAddress]
    have agree : out.mem.read64 (savedArea s + BitVec.ofNat 64 (8*i)) =
        (frameMem s 96#64).read64 (savedArea s + BitVec.ofNat 64 (8*i)) := by
      apply read64_eq_of_cells
      intro j
      exact (saved _ (inside i hi j.val j.isLt)).trans
        (saved_kept_after_copy entry done (inside i hi j.val j.isLt))
    rw [agree]
    unfold frameMem
    exact writeWords_word _ _ _ 12 i hi (by decide)

end Discv5.Hash.ARM64
