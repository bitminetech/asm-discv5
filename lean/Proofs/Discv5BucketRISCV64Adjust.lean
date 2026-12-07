import Proofs.Discv5BucketRISCV64Call

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)

def thresholdValue (distance : Address) : Address :=
  if distance.toNat ≤ 240 then 0 else distance - 240#64

private theorem plus_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem branch_target_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (offset : Nat) (within : offset < 84) (even : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  have valid := entry.callerValid
  change base.toNat + 84 ≤ 2^64 at valid
  have baseAligned := entry.alignment
  have addressEven : (base + BitVec.ofNat 64 offset).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + offset < 2^64 by omega)]
    omega
  exact halfword_aligned_of_toNat _ addressEven

private theorem native_threshold (u : Machine) (pc distance : Address)
    (atPC : u.regs.get? .PC = some pc) (a0 : u.regs.get? .x10 = some distance)
    (t0 : u.regs.get? .x5 = some 240#64)
    (atTarget : Sail.BitVec.access (pc + 10#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    (executeScalar (.BTYPE (10, .Regidx 10, .Regidx 5, .BGEU))).run u =
      .ok (.Retire_Success ()) (if distance.toNat ≤ 240 then put u .nextPC (pc + 10#64) else u) := by
  have left : (rX_bits (.Regidx 5#5)).run u = .ok 240#64 u := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x5 _ t0]
  have right : (rX_bits (.Regidx 10#5)).run u = .ok distance u := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ a0]
  have offset : sign_extend (m := 64) (10 : BitVec 13) = 10#64 := rfl
  change (execute_BTYPE 10 (.Regidx 10#5) (.Regidx 5#5) .BGEU).run u = _
  simp only [execute_BTYPE, run_bind, left, right, offset]
  have ordering : zopz0zKzJ_u (240#64) distance = decide (distance.toNat ≤ 240) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    omega
  rw [ordering]
  by_cases take : distance.toNat ≤ 240
  · simp only [take, if_true, decide_true, run_pure, run_bind, run_read u .PC pc atPC,
      permit_jump u _ atTarget compressed]
  · simp [take, RETIRE_SUCCESS]

private theorem native_skip (u : Machine) (pc next : Address)
    (atPC : u.regs.get? .PC = some pc) (atNext : u.regs.get? .nextPC = some next)
    (atTarget : Sail.BitVec.access (pc + 4#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run u = .ok true u) :
    (executeScalar (.JAL (4, .Regidx 0))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (pc + 4#64)) := by
  have jump := permit_jump u (pc + 4#64) atTarget compressed
  simp only [executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_JAL, get_next_pc, run_bind,
    run_read u .nextPC next atNext, run_read u .PC pc atPC,
    show sign_extend (m := 64) (4 : BitVec 21) = 4#64 from rfl, jump]
  rfl

def advance (s : Machine) (next : Address) : Machine := put (put s .nextPC next) .PC next

def advanceData (s : Machine) (next : Address) (dst : Register) (value : RegisterType dst) : Machine :=
  put (put (put s .nextPC next) dst value) .PC next

theorem advance_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (next : Address) :
    Frame p s (advance t next) := (frame.put .nextPC next rfl).put .PC next rfl

theorem advance_data_frame {p : Placement} {s t : Machine} (frame : Frame p s t)
    (next : Address) (dst : Register) (value : RegisterType dst) (writable : volatile dst = true) :
    Frame p s (advanceData t next dst value) := (((frame.put .nextPC next rfl).put dst value writable).put .PC next rfl)

private theorem linear_data {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (index : Fin 36) (reg : Register) (value : RegisterType reg) (next : Address)
    (notNext : .nextPC ≠ reg)
    (ignores : effectiveAddress s (siteAt index) = 0)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    (fall : base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (effect : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (put (put s .nextPC next) reg value)) :
    BodyReplay base (link initial) s [observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) 0]
      (advanceData s next reg value) := by
  have step := retire_at entry frame (site_mem index) pc (by rwa [fall])
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  simpa only [observed, ignores, advanceData] using step

theorem put_replace (s : Machine) (r : Register) (earlier later : RegisterType r) :
    put (put s r earlier) r later = put s r later := by
  unfold put
  simp
  apply Std.ExtDHashMap.ext_get?
  intro q
  by_cases hit : r = q
  · subst q
    simp only [Std.ExtDHashMap.get?_insert_self]
  · simp [Std.ExtDHashMap.get?_insert, hit]

private theorem threshold_load {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (pc : s.regs.get? .PC = some (resume base)) :
    BodyReplay base (link initial) s [observe (base + 36#64) (siteAt 16) 0]
      (advanceData s (base + 40#64) .x5 240#64) := by
  apply linear_data entry frame 16 .x5 240#64 (base + 40#64) (by decide) rfl pc
  · exact plus_offset base 36 4
  · exact add_immediate 240 (.Regidx 0) (.Regidx 5) 0 (by rfl) (by rfl)

private def selectPC (base d : Address) : Address := base + (if d.toNat ≤ 240 then 50#64 else 44#64)

private theorem threshold_branch {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (d : Address)
    (pc : s.regs.get? .PC = some (base + 40#64)) (a0 : s.regs.get? .x10 = some d)
    (t0 : s.regs.get? .x5 = some 240#64) :
    BodyReplay base (link initial) s [observe (base + 40#64) (siteAt 17) 0] (advance s (selectPC base d)) := by
  let after := put s .nextPC (base + 44#64)
  have live := frame.put .nextPC (base + 44#64) rfl
  have targetEq : base + 40#64 + 10#64 = base + 50#64 := plus_offset base 40 10
  have fallEq : base + 40#64 + 4#64 = base + 44#64 := plus_offset base 40 4
  have aligned : Sail.BitVec.access (base + 40#64 + 10#64) 0 = 0#1 := by
    rw [targetEq]
    exact branch_target_aligned entry 50 (by decide) (by decide)
  have replay := native_threshold after (base + 40#64) d
    ((read_put_other _ _ _ _ (by decide)).trans pc)
    ((read_put_other _ _ _ _ (by decide)).trans a0)
    ((read_put_other _ _ _ _ (by decide)).trans t0)
    aligned (entry.platform.profile after live.stable).1
  rw [targetEq] at replay
  have exactEffect : (executeScalar (siteAt 17).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 17).offset + BitVec.ofNat 64 (siteAt 17).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (selectPC base d)) := by
    change (executeScalar _).run (put s .nextPC (base + 40#64 + 4#64)) = _
    rw [fallEq]
    by_cases positive : d.toNat ≤ 240
    · simp only [positive, if_true, selectPC] at replay ⊢
      simpa only [after, put_replace] using replay
    · simpa only [positive, if_false, selectPC, after] using replay
  have run := retire_at entry frame (site_mem 17) pc exactEffect (read_put _ _ _)
  exact run

private theorem threshold_subtract {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (d : Address)
    (pc : s.regs.get? .PC = some (base + 44#64)) (a0 : s.regs.get? .x10 = some d) :
    BodyReplay base (link initial) s [observe (base + 44#64) (siteAt 18) 0]
      (advanceData s (base + 48#64) .x10 (d - 240#64)) := by
  apply linear_data entry frame 18 .x10 (d - 240#64) (base + 48#64) (by decide) rfl pc
  · exact plus_offset base 44 4
  · let after := put s .nextPC (base + 48#64)
    have known : after.regs.get? .x10 = some d := (read_put_other _ _ _ _ (by decide)).trans a0
    have value : (rX_bits (.Regidx 10)).run after = .ok d after := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read after .x10 d known]
    exact add_immediate (-240) (.Regidx 10) (.Regidx 10) d value (by rw [BitVec.sub_eq_add_neg]; rfl)

private theorem threshold_skip {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (pc : s.regs.get? .PC = some (base + 48#64)) :
    BodyReplay base (link initial) s [observe (base + 48#64) (siteAt 19) 0] (advance s (base + 52#64)) := by
  let after := put s .nextPC (base + 50#64)
  have live := frame.put .nextPC (base + 50#64) rfl
  have targetEq : base + 48#64 + 4#64 = base + 52#64 := plus_offset base 48 4
  have fallEq : base + 48#64 + 2#64 = base + 50#64 := plus_offset base 48 2
  have aligned : Sail.BitVec.access (base + 48#64 + 4#64) 0 = 0#1 := by
    rw [targetEq]
    exact branch_target_aligned entry 52 (by decide) (by decide)
  have jump := native_skip after (base + 48#64) (base + 50#64)
    ((read_put_other _ _ _ _ (by decide)).trans pc) (read_put _ _ _) aligned
    (entry.platform.profile after live.stable).1
  rw [targetEq] at jump
  have effect : (executeScalar (siteAt 19).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 19).offset + BitVec.ofNat 64 (siteAt 19).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (base + 52#64)) := by
    change (executeScalar _).run (put s .nextPC (base + 48#64 + 2#64)) = _
    rw [fallEq]
    simpa only [after, put_replace] using jump
  exact retire_at entry frame (site_mem 19) pc effect (read_put _ _ _)

private theorem threshold_zero {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (pc : s.regs.get? .PC = some (base + 50#64)) :
    BodyReplay base (link initial) s [observe (base + 50#64) (siteAt 20) 0]
      (advanceData s (base + 52#64) .x10 0) := by
  apply linear_data entry frame 20 .x10 0 (base + 52#64) (by decide) rfl pc
  · exact plus_offset base 50 2
  · exact add_immediate 0 (.Regidx 0) (.Regidx 10) 0 (by rfl) (by rfl)

def adjustTrace (base distance : Address) : List Access :=
  observe (base + 36#64) (siteAt 16) 0 :: observe (base + 40#64) (siteAt 17) 0 ::
    if distance.toNat ≤ 240 then [observe (base + 50#64) (siteAt 20) 0]
    else [observe (base + 44#64) (siteAt 18) 0, observe (base + 48#64) (siteAt 19) 0]

theorem adjust_bucket {p : Placement} {initial s : Machine} {base distance : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (resume base)) (a0 : s.regs.get? .x10 = some distance) :
    ∃ t, BodyReplay base (link initial) s (adjustTrace base distance) t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (base + 52#64) ∧ t.regs.get? .x10 = some (thresholdValue distance) ∧
      t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let loaded := advanceData s (base + 40#64) .x5 240#64
  let branched := advance loaded (selectPC base distance)
  have first := threshold_load entry frame pc
  have loadedFrame : Frame p initial loaded := advance_data_frame frame _ .x5 _ rfl
  have t0 : loaded.regs.get? .x5 = some 240#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have loadedRet : loaded.regs.get? .x10 = some distance :=
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans a0))
  have second := threshold_branch entry loadedFrame distance (read_put _ _ _) loadedRet t0
  have branchedFrame : Frame p initial branched := advance_frame loadedFrame _
  have branchPC : branched.regs.get? .PC = some (selectPC base distance) := read_put _ _ _
  have branchSP : branched.regs.get? .x2 = s.regs.get? .x2 := by
    unfold branched loaded advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have branchRet : branched.regs.get? .x10 = some distance :=
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans loadedRet)
  by_cases small : distance.toNat ≤ 240
  · let last := advanceData branched (base + 52#64) .x10 0
    have fromPC : branched.regs.get? .PC = some (base + 50#64) := by simpa [selectPC, small] using branchPC
    have third := threshold_zero entry branchedFrame fromPC
    refine ⟨last, ?_, advance_data_frame branchedFrame _ .x10 _ rfl, read_put _ _ _, ?_, rfl, ?_⟩
    · simpa only [adjustTrace, small, if_true, List.cons_append, List.nil_append] using (first.append second).append third
    · rw [thresholdValue, if_pos small]
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    · unfold last advanceData
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide), branchSP]
  · let subtracted := advanceData branched (base + 48#64) .x10 (distance - 240#64)
    let last := advance subtracted (base + 52#64)
    have fromPC : branched.regs.get? .PC = some (base + 44#64) := by simpa [selectPC, small] using branchPC
    have third := threshold_subtract entry branchedFrame distance fromPC branchRet
    have subFrame : Frame p initial subtracted := advance_data_frame branchedFrame _ .x10 _ rfl
    have fourth := threshold_skip entry subFrame (read_put _ _ _)
    refine ⟨last, ?_, advance_frame subFrame _, read_put _ _ _, ?_, rfl, ?_⟩
    · simpa only [adjustTrace, small, if_false, List.cons_append, List.nil_append] using
        ((first.append second).append third).append fourth
    · rw [thresholdValue, if_neg small]
      exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
        ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)))
    · unfold last subtracted advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact branchSP

end Discv5.Bucket.RISCV64
