import Proofs.Discv5NodeRemoveARM64Prologue

namespace Discv5.Model.NodeRemove.ARM64
set_option maxRecDepth 4000
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (resultAddress slotAddress)
open Discv5.Reference.NodeRemove (promoteStores)

def finishTrace (base scratchAddress : Address) (selected : Option Address) : List Observation :=
  noAccess base [24] ++
    (match selected with
    | none => []
    | some a => noAccess base [25] ++
      [(sitePC base 26, some (.write (a + 104) 1)),
       (sitePC base 27, some (.write (a + 106) 1)),
       (sitePC base 28, some (.write (a + 107) 1)),
       (sitePC base 29, some (.read (scratchAddress + 24) 8)),
       (sitePC base 30, some (.write (a + 128) 8))]) ++ noAccess base [31]

theorem Preserves.keepReg {s t : State} (pres : Preserves s t)
    (i : BitVec 5) (normal : i ≠ 31#5) (keep : ¬ clobbered i) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  unfold State.readReg64
  simp only [beq_iff_eq, normal, if_false]
  exact pres.registers i keep

theorem Preserves.scratch_same {s t : State} (pres : Preserves s t) : scratch t = scratch s :=
  pres.keepReg 0 (by decide) (by unfold clobbered; decide)

theorem Preserves.link_same {s t : State} (pres : Preserves s t) : link t = link s :=
  pres.keepReg 30 (by decide) (by unfold clobbered; decide)

structure PromotionLayout (base sScratch a : Address) : Prop where
  codeSeparate : ∀ site : Fin 32, ∀ j, j < 4 → ∀ k,
    (k = 104 ∨ k = 106 ∨ k = 107 ∨ 128 ≤ k ∧ k < 136) →
      sitePC base site + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k
  nowSeparate : ∀ j, j < 8 → ∀ k, (k = 104 ∨ k = 106 ∨ k = 107) →
      sScratch + 24#64 + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k

set_option maxHeartbeats 4000000 in
theorem promote_finish {base a : Address} {s : State}
    (start : Cursor base 25 s) (selected : s.readReg64 (.gpr 12) = a)
    (nowPermit : s.mem.canRead (scratch s + 24#64) 8 = true)
    (grants : PromotionGrants s.mem a) (layout : PromotionLayout base (scratch s) a) :
    ∃ t, FramedReplay base s (finishTrace base (scratch s) (some a)).tail t ∧
      t.pc = link s ∧
      t.mem = (promoteStores a (currentTime s)).foldl applyStore s.mem := by
  let m1 := s.mem.write8 (a + 104#64) 1
  let m2 := m1.write8 (a + 106#64) 0
  let m3 := m2.write8 (a + 107#64) 0
  let m4 := m3.write64 (a + 128#64) (currentTime s)
  have im1 : ImageLoaded base m1 := write8_loaded start.loaded
    (fun site j h => layout.codeSeparate site j h 104 (Or.inl rfl))
  have im2 : ImageLoaded base m2 := write8_loaded im1
    (fun site j h => layout.codeSeparate site j h 106 (Or.inr (Or.inl rfl)))
  have im3 : ImageLoaded base m3 := write8_loaded im2
    (fun site j h => layout.codeSeparate site j h 107 (Or.inr (Or.inr (Or.inl rfl))))
  have im4 : ImageLoaded base m4 := write64_loaded im3 (by
    intro site i hi j hj
    have shift : a + 128#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (128 + j) := by
      rw [BitVec.add_assoc, show 128#64 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
    rw [shift]
    exact layout.codeSeparate site i hi (128 + j) (Or.inr (Or.inr (Or.inr (by omega)))))
  have h25 := site25 start
  let x := writeAt s 9 1#64 (sitePC base 26)
  have sx : Cursor base 26 x := h25.2
  have x12 : x.readReg64 (.gpr 12) = a :=
    (write_other s 9 12 1#64 (sitePC base 26) (by decide)).trans selected
  have x9 : x.readReg64 (.gpr 9) = 1#64 := write_same s 9 _ _ (by decide)
  have xm : x.mem = s.mem := write_mem s 9 _ _
  let u := setMemoryAt x m1 (sitePC base 27)
  have h26 : FramedReplay base x [(sitePC base 26, some (Access.write (a + 104) 1))] u ∧
      Cursor base 27 u := by
    simpa only [x12, xm, x9] using site26 sx
      (by simpa only [x12, xm] using grants.marker)
      (by simpa only [x12, xm, x9] using im1)
  have u12 : u.readReg64 (.gpr 12) = a := x12
  let v := setMemoryAt u m2 (sitePC base 28)
  have h27 : FramedReplay base u [(sitePC base 27, some (Access.write (a + 106) 1))] v ∧
      Cursor base 28 v := by
    have writable : m1.canWrite (a + 106#64) 1 = true := by
      simpa only [m1, write8_canWrite] using grants.live
    simpa only [u12] using site27 h26.2
      (by simpa only [u12] using writable) (by simpa only [u12] using im2)
  have v12 : v.readReg64 (.gpr 12) = a := u12
  let w := setMemoryAt v m3 (sitePC base 29)
  have h28 : FramedReplay base v [(sitePC base 28, some (Access.write (a + 107) 1))] w ∧
      Cursor base 29 w := by
    have writable : m2.canWrite (a + 107#64) 1 = true := by
      simpa only [m2, m1, write8_canWrite] using grants.fails
    simpa only [v12] using site28 h27.2
      (by simpa only [v12] using writable) (by simpa only [v12] using im3)
  have w0 : w.readReg64 (.gpr 0) = scratch s := write_other s 9 0 1#64 (sitePC base 26) (by decide)
  have nowSame : m3.read64 (scratch s + 24#64) = currentTime s := by
    unfold m3 m2 m1 currentTime
    rw [write8_read64_other _ _ _ _ (fun j h => layout.nowSeparate j h 107 (Or.inr (Or.inr rfl))),
      write8_read64_other _ _ _ _ (fun j h => layout.nowSeparate j h 106 (Or.inr (Or.inl rfl))),
      write8_read64_other _ _ _ _ (fun j h => layout.nowSeparate j h 104 (Or.inl rfl))]
  let y := writeAt w 9 (currentTime s) (sitePC base 30)
  have h29 : FramedReplay base w [(sitePC base 29, some (Access.read (scratch s + 24) 8))] y ∧
      Cursor base 30 y := by
    have readable : m3.canRead (scratch s + 24#64) 8 = true :=
      write8_canRead m2 _ _ _ _ (write8_canRead m1 _ _ _ _ (write8_canRead s.mem _ _ _ _ nowPermit))
    have wmem : w.mem = m3 := rfl
    simpa only [w0, wmem, nowSame] using site29 h28.2 (by simpa only [w0, wmem] using readable)
  have y12 : y.readReg64 (.gpr 12) = a :=
    (write_other w 9 12 (currentTime s) (sitePC base 30) (by decide)).trans v12
  have y9 : y.readReg64 (.gpr 9) = currentTime s := write_same w 9 _ _ (by decide)
  have ym : y.mem = m3 := write_mem w 9 _ _
  let z := setMemoryAt y m4 (sitePC base 31)
  have h30 : FramedReplay base y [(sitePC base 30, some (Access.write (a + 128) 8))] z ∧
      Cursor base 31 z := by
    have writable : m3.canWrite (a + 128#64) 8 = true := by
      simpa only [m3, m2, m1, write8_canWrite] using grants.check
    simpa only [ym, y12, y9] using site30 h29.2
      (by simpa only [ym, y12] using writable) (by simpa only [ym, y12, y9] using im4)
  have beforeRet := h25.1.trans (h26.1.trans (h27.1.trans (h28.1.trans (h29.1.trans h30.1))))
  refine ⟨_, beforeRet.trans (site31 h30.2), ?_, rfl⟩
  exact beforeRet.kept.link_same

end Discv5.Model.NodeRemove.ARM64
