import Proofs.Discv5EntrySetARM64Loans
import Proofs.Discv5EntrySetARM64Compare

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in)

open Discv5.Copy.ARM64 (destination source size)

structure CopyAuthority (s u : State) : Prop where
  caller : ImageLoaded s.pc u.mem
  child : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) u.mem
  running : u.status = .Running
  stackAligned : u.sp.toNat % 16 = 0
  read : ∀ r ∈ readRegions s, u.mem.canRead r.base r.size = true
  write : u.mem.canWrite (table s).base (table s).size = true

theorem transfer_entry {s u : State} (entry : Entry s) (authority : CopyAuthority s u)
    (i next : Site) (nextPC : sitePC s.pc i + 4 = sitePC s.pc next)
    (src dst : Region) (srcValid : src.Valid) (dstValid : dst.Valid)
    (args : source u = src.base ∧ destination u = dst.base ∧ size u = src.size ∧ dst.size = src.size)
    (srcRead : u.mem.canRead src.base src.size = true) (dstWrite : u.mem.canWrite dst.base dst.size = true)
    (dstLoan : ∀ a, Within dst.base dst.size a → (table s).Contains a)
    (safe : src.Disjoint dst) :
    Discv5.Copy.ARM64.Entry (linkedState s.pc i u) := by
  let child := linkedState s.pc i u
  have near : Discv5.Copy.ARM64.continuation child = sitePC s.pc next :=
    (linked_resume s.pc i u).trans nextPC
  have callerValid := entry.codeValid (code s) (by simp [textRegions])
  have childValid := entry.codeValid (copyCode s) (by simp [textRegions])
  have fit : 4 * next.val < 324 := by have := next.isLt; omega
  have returnInside : (code s).Contains (sitePC s.pc next) := offset_in callerValid fit
  have outside : ¬ Within (copyPC s.pc) 48 (Discv5.Copy.ARM64.continuation child) := by
    intro ln
    rw [near] at ln
    exact entry.codeDisjoint _ returnInside (within_region (copyCode s) childValid ln)
  obtain ⟨srcReg, dstReg, n, dn⟩ := args
  have childSrc : source child = src.base := srcReg
  have childDst : destination child = dst.base := dstReg
  have childN : size child = src.size := n
  have dstWithin (a : Address) (inside : Within (destination child) (size child) a) : dst.Contains a := by
    rw [childDst, childN, ← dn] at inside
    exact within_region dst dstValid inside
  refine {
    cursor := {
      live := ⟨authority.child, authority.running, outside⟩
      count := rfl
      writable := ?_
      readable := ?_
      codeSeparate := ?_
      buffersSeparate := ?_ }
    codeValid := childValid
    sourceValid := ?_
    outputValid := ?_
    stackAligned := authority.stackAligned
    returnAligned := near.symm ▸ (authority.caller next).1
    returnExecutable := ?_ }
  · change u.mem.canWrite (destination child) (size child) = true
    rw [childDst, childN, ← dn]
    exact dstWrite
  · change u.mem.canRead (source child) (size child) = true
    rwa [childSrc, childN]
  · intro a codeHit hit
    have hitDst : Within dst.base dst.size a := by
      change Within (destination child) (size child) a at hit
      rwa [childDst, childN, ← dn] at hit
    exact entry.tableApart (copyCode s) (by simp) a (dstLoan _ hitDst)
      (within_region (copyCode s) childValid codeHit)
  · intro a sourceHit hit
    change Within (source child) (size child) a at sourceHit
    rw [childSrc, childN] at sourceHit
    exact safe a (within_region _ srcValid sourceHit) (dstWithin a hit)
  · change (Region.mk (source child) (size child)).Valid
    rw [childSrc, childN]
    exact srcValid
  · change (Region.mk (destination child) (size child)).Valid
    rw [childDst, childN, ← dn]
    exact dstValid
  · change u.mem.canExec (Discv5.Copy.ARM64.continuation child) 4 = true
    rw [near]
    exact (authority.caller next).2.1

theorem shift_loan {s u : State} (entry : Entry s) (authority : CopyAuthority s u)
    {j : Nat} (positive : 0 < j) (valid : j < capacity)
    (args : source u = (slotRegion s (j - 1) 0 slotSize).base ∧
      destination u = (slotRegion s j 0 slotSize).base ∧ size u = slotSize) :
    Discv5.Copy.ARM64.Entry (linkedState s.pc 52 u) := by
  have predecessor : j - 1 < capacity := by omega
  have tableRead := authority.read (table s) (by simp [readRegions])
  exact transfer_entry entry authority 52 53 (site_add _ _ _ _ (by decide))
    (slotRegion s (j - 1) 0 slotSize) (slotRegion s j 0 slotSize)
    (slot_valid entry predecessor (by decide) (by simp))
    (slot_valid entry valid (by decide) (by simp))
    ⟨args.1, args.2.1, args.2.2, rfl⟩
    (read_piece _ _ (slot_fits (s := s) predecessor (by simp)) tableRead)
    (write_piece _ _ (slot_fits (s := s) valid (by simp)) authority.write)
    (fun _ hit => slot_subset entry valid (by simp) hit)
    (separate_slots entry predecessor valid (by omega))

private theorem payload_loan {s u : State} (entry : Entry s) (authority : CopyAuthority s u)
    (site next : Site) (link : sitePC s.pc site + 4 = sitePC s.pc next)
    {i off : Nat} (slot : i < capacity) (offFit : off < slotSize)
    (input : Region) (readable : input = keyLoan s ∨ input = valueLoan s)
    (fit : off + input.size ≤ slotSize)
    (args : source u = input.base ∧ destination u = (slotRegion s i off input.size).base ∧ size u = input.size) :
    Discv5.Copy.ARM64.Entry (linkedState s.pc site u) := by
  have inputRead : input ∈ readRegions s := by
    rcases readable with rfl | rfl <;> simp [readRegions]
  have inputAway : (table s).Disjoint input := by
    apply entry.tableApart
    rcases readable with rfl | rfl <;> simp
  have geometry : input.Disjoint (slotRegion s i off input.size) := by
    intro a inSource inDest
    have existsIndex : ∃ k < input.size, a = (slotRegion s i off input.size).base + BitVec.ofNat 64 k := by
      let offset := a.toNat - (slotRegion s i off input.size).base.toNat
      change (slotRegion s i off input.size).base.toNat ≤ a.toNat ∧
        a.toNat < (slotRegion s i off input.size).base.toNat + input.size at inDest
      refine ⟨offset, by unfold offset; omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      have small := a.isLt
      have offSmall : offset < 2^64 := by unfold offset; omega
      have add : (slotRegion s i off input.size).base.toNat + offset = a.toNat := by unfold offset; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall, add, Nat.mod_eq_of_lt small]
    exact inputAway _ (slot_subset entry slot fit existsIndex) inSource
  exact transfer_entry entry authority site next link input (slotRegion s i off input.size)
    (entry.readValid _ inputRead) (slot_valid entry slot offFit fit) ⟨args.1, args.2.1, args.2.2, rfl⟩
    (authority.read _ inputRead) (write_piece _ _ (slot_fits (s := s) slot fit) authority.write)
    (fun _ inside => slot_subset entry slot fit inside) geometry

theorem key_loan {s u : State} (entry : Entry s) (authority : CopyAuthority s u)
    {i : Nat} (slot : i < capacity)
    (args : source u = (keyLoan s).base ∧ destination u = (slotRegion s i keyOffset (keyLength s)).base ∧
      size u = keyLength s) :
    Discv5.Copy.ARM64.Entry (linkedState s.pc 66 u) := by
  have fit := entry.keySize.2
  change keyLength s ≤ 16 at fit
  exact payload_loan entry authority 66 67 (site_add _ _ _ _ (by decide)) slot (by decide)
    (keyLoan s) (.inl rfl) (by change 8 + keyLength s ≤ 96; omega) args

theorem value_loan {s u : State} (entry : Entry s) (authority : CopyAuthority s u)
    {i : Nat} (slot : i < capacity)
    (args : source u = (valueLoan s).base ∧ destination u = (slotRegion s i valueOffset (valueLength s)).base ∧
      size u = valueLength s) :
    Discv5.Copy.ARM64.Entry (linkedState s.pc 70 u) := by
  have fit := entry.valueSize
  change valueLength s ≤ 64 at fit
  exact payload_loan entry authority 70 71 (site_add _ _ _ _ (by decide)) slot (by decide)
    (valueLoan s) (.inr rfl) (by change 24 + valueLength s ≤ 96; omega) args

end Discv5.EntrySet.ARM64
