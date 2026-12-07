import Proofs.Discv5RequestMessageRISCV64FindnodeLoop

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def distancesPayload (p : Placement) (s : Machine) : List (BitVec 8) :=
  BitVec.ofNat 8 (192 + (distanceBody (distances p s)).length) :: distanceBody (distances p s)

theorem findnode_finish {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (scan : ScanCursor p initial base 49 s (distanceCount p initial))
    (small : distanceCount p initial ≤ 3)
    (body : TempAgrees p initial s 10 (distanceBody (distances p initial)))
    (identifier : TempAgrees p initial s 0 (idBytes p initial)) :
    ∃ t, CallerReplay base (link initial) s
      [event base 49, event base 50, event base 51 (source initial + 9#64), event base 52, event base 53] t ∧
      Cursor p initial base 54 t ∧ t.regs.get? .x26 = some (scratch initial) ∧ t.regs.get? .x11 = some 3#64 ∧
      t.regs.get? .x12 = some (source initial + BitVec.ofNat 64 ((idBytes p initial ++ distancesPayload p initial).length)) ∧
      TempAgrees p initial t 0 (idBytes p initial ++ distancesPayload p initial) := by
  let n := (distanceBody (distances p initial)).length
  have len : n ≤ 27 := by
    have h := distance_payload_bound (distances p initial)
    rw [distance_list_length] at h
    unfold n
    omega
  have current : nextDistance p initial (distanceCount p initial) = source initial + BitVec.ofNat 64 (10 + n) := by
    unfold nextDistance distanceBodySoFar n
    rw [← distance_list_length p initial, List.take_length]
  have whereAt : Gpr.read (prepared base 49 s) .x18 = some (source initial + BitVec.ofNat 64 (10 + n)) :=
    (read_put_other _ _ _ _ (by decide)).trans (scan.position.trans (congrArg some current))
  have startAt : Gpr.read (prepared base 49 s) .x19 = some (source initial + 9#64) :=
    (read_put_other _ _ _ _ (by decide)).trans scan.bodyStart
  obtain ⟨r49, c49⟩ := scan.cursor.subAt (j := 50) entry .x5 .x18 .x19 _ _ whereAt startAt rfl rfl
  have amount : source initial + BitVec.ofNat 64 (10 + n) - (source initial + 9#64) =
      BitVec.ofNat 64 (1 + n) := by
    rw [show 10 + n = 9 + (1 + n) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    change source initial + 9#64 + BitVec.ofNat 64 (1 + n) - (source initial + 9#64) = _
    rw [BitVec.add_comm (source initial + 9#64), BitVec.add_sub_cancel]
  rw [amount] at r49 c49
  let u := writeAdvance base 49 s .x5 (BitVec.ofNat 64 (1 + n)) (sitePC base 50)
  have amountRead : Gpr.read (prepared base 50 u) .x5 = some (BitVec.ofNat 64 (1 + n)) := by
    simp (config := {decide := true}) only [u, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  obtain ⟨r50, c50⟩ := c49.addAt (j := 51) entry .x5 .x5 _ 191 amountRead rfl rfl
  let tag := BitVec.ofNat 64 (192 + n)
  have tagWord : BitVec.ofNat 64 (1 + n) + (191 : BitVec 12).signExtend 64 = tag := by
    change BitVec.ofNat 64 (1 + n) + BitVec.ofNat 64 191 = BitVec.ofNat 64 (192 + n)
    rw [← BitVec.ofNat_add, show 1 + n + 191 = 192 + n by omega]
  rw [tagWord] at r50 c50
  let v := writeAdvance base 50 u .x5 tag (sitePC base 51)
  have tagRead : Gpr.read (prepared base 51 v) .x5 = some tag := by
    simp (config := {decide := true}) only [v, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  have ptr : v.regs.get? .x19 = some (source initial + 9#64) := by
    simp (config := {decide := true}) only [v, u, prepared, writeAdvance, Gpr.write, read_put_other, scan.bodyStart]
  have ptrRead : Gpr.read (prepared base 51 v) .x19 = some (source initial + 9#64) :=
    (read_put_other _ _ _ _ (by decide)).trans ptr
  have owns : (temporary initial).Contains (source initial + 9#64) := by
    have span := regionSpan (temporary_valid entry) (offset := 9) (width := 1) (by change 10 ≤ 37; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
  have obs : observed v (sitePC base 51) (siteAt 51) = event base 51 (source initial + 9#64) := by
    have addr : effectiveAddress v (siteAt 51) = source initial + 9#64 := by
      change (v.regs.get? .x19).getD 0 + 0#64 = _
      rw [ptr, Option.getD_some, BitVec.add_zero]
    simp only [observed, event, addr]
  obtain ⟨r51, c51⟩ := c50.storeTemp (j := 52) entry tag (source initial + 9#64) .x19
    tagRead ptrRead owns rfl obs rfl
  let w := byteAdvance p base 51 v (source initial + 9#64) tag (sitePC base 52)
  have positionRead : Gpr.read (prepared base 52 w) .x18 = some (source initial + BitVec.ofNat 64 (10 + n)) := by
    simp (config := {decide := true}) only [w, v, u, byteAdvance, prepared, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, show ∀ m a b, (patchRAM m a b).regs = m.regs by intros; rfl]
    exact scan.position.trans (congrArg some current)
  obtain ⟨r52, c52⟩ := c51.sumAt (j := 53) entry .x12 .zero .x18 0 _ rfl positionRead rfl rfl
  obtain ⟨r53, c53⟩ := c52.addAt (j := 54) entry .x11 .zero 0 3 rfl rfl rfl
  let x := writeAdvance base 52 w .x12 (0#64 + (source initial + BitVec.ofNat 64 (10 + n))) (sitePC base 53)
  let t := writeAdvance base 53 x .x11 (0#64 + (3 : BitVec 12).signExtend 64) (sitePC base 54)
  have mem : t.mem = (patchRAM s (p.physical (source initial + 9#64)) (tag.truncate 8)).mem := rfl
  have retained (idx : Nat) (fits : idx < 37) (other : idx ≠ 9) :
      (view p t).byteAt (source initial + BitVec.ofNat 64 idx) =
        (view p s).byteAt (source initial + BitVec.ofNat 64 idx) := by
    have noAlias := temp_unaliased entry fits (show 9 < 37 by decide) other
    change (t.mem[(p.physical _).toNat]?).getD 0 = (s.mem[(p.physical _).toNat]?).getD 0
    rw [mem, patchRAM_outside _ _ _ _ (fun eq => noAlias (BitVec.eq_of_toNat_eq eq))]
  have sameId : TempAgrees p initial t 0 (idBytes p initial) := by
    intro i
    have early := Nat.lt_of_lt_of_eq i.isLt (idBytes_length p initial)
    rw [retained (0 + i.val) (by omega) (by omega)]
    exact identifier i
  have sameBody : TempAgrees p initial t 10 (distanceBody (distances p initial)) := by
    intro i
    have within : i.val < n := i.isLt
    rw [retained (10 + i.val) (by omega) (by omega)]
    exact body i
  have newTag : TempAgrees p initial t 9 [BitVec.ofNat 8 (192 + n)] := by
    rintro ⟨i, fit⟩
    have zero : i = 0 := by simp only [List.length_cons, List.length_nil] at fit; omega
    subst i
    change (t.mem[(p.physical (source initial + 9#64)).toNat]?).getD 0 = BitVec.ofNat 8 (192 + n)
    rw [mem, patchRAM_at, Option.getD_some]
    change (BitVec.ofNat 64 (192 + n)).setWidth 8 = BitVec.ofNat 8 (192 + n)
    exact BitVec.setWidth_ofNat_of_le (by decide) _
  refine ⟨t, ((((r49.append r50).append r51).append r52).append r53), c53, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [t, x, w, v, u, byteAdvance, prepared, writeAdvance, Gpr.write,
      read_put_other, scan.scratchReg, show ∀ m a b, (patchRAM m a b).regs = m.regs by intros; rfl]
  · simp (config := {decide := true}) only [t, x, w, v, u, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [t, x, w, v, u, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
    rw [BitVec.zero_add]
    rw [List.length_append, idBytes_length]
    change some (source initial + BitVec.ofNat 64 (10 + n)) = some (source initial + BitVec.ofNat 64 (9 + (n + 1)))
    rw [show 10 + n = 9 + (n + 1) by omega]
  · have tail := newTag.concat sameBody
    have offset : 0 + (idBytes p initial).length = 9 := by simp only [Nat.zero_add, idBytes_length]
    exact sameId.concat (offset.symm ▸ tail)

end Discv5.RequestMessage.RISCV64
