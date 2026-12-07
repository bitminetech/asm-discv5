import Proofs.Discv5CandidateFindRISCV64Data
import Proofs.Discv5ByteEqualRISCV64Replay

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link put_replace)
open Discv5.Reference.CandidateFind hiding slotAddress

local notation "candidateAddress" => Discv5.Reference.CandidateFind.slotAddress
local notation "ChildFrame" => Discv5.Model.ByteEqual.RISCV64.Preserves

abbrev CheckedCompare := Discv5.Requirements.ByteEqual.RISCV64.Expected

theorem target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (target base).toNat = base.toNat - 10048 := BitVec.toNat_sub_of_le entry.calleeBelow

theorem target_even {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (target base).toNat % 4 = 0 := by
  rw [target_nat entry]
  have align := entry.alignment
  have room := entry.calleeBelow
  omega

theorem child_inherits {p : Placement} {initial s t : Machine}
    (head : Frame p initial s) (kept : ChildFrame s t) : Frame p initial t := by
  have covered : ∀ r : Register, volatile r = false → Discv5.Model.ByteEqual.RISCV64.writable r = false := by
    intro r
    cases r <;> decide
  have fixed : Kept s t :=
    ⟨fun r h => kept.registers r (covered r h), kept.tags, kept.output, kept.counter, kept.choice⟩
  exact ⟨⟨head.stable.1.trans fixed, fun addr immutable => (congrArg (fun m => m[addr.toNat]?) kept.memory).trans (head.stable.2 addr immutable)⟩,
    fun addr outside => (congrArg (fun m => m[addr.toNat]?) kept.memory).trans (head.outside addr outside)⟩

theorem callee_base_inside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (calleeCode base).Contains (target base) := by
  have grant := address_span entry.calleeValid (off := 0) (width := 1) (by decide : 0 + 1 ≤ 36) 0 (by decide)
  simpa [calleeCode] using grant

theorem callee_loaded {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view p t) (target base) := by
  intro i within
  have inside := address_span entry.calleeValid (off := i) (width := 1)
    (by change i < 34 at within; change i + 1 ≤ 36; omega) 0 (by decide)
  have inCode : InputCode base (target base + BitVec.ofNat 64 i) := by
    right
    simpa [calleeCode] using inside
  exact (code_unchanged entry frame inCode).trans (entry.calleeLoaded i within)

theorem loan_offset {r : Region} {addr : Address} (h : r.Contains addr) :
    ∃ j < r.size, r.base + BitVec.ofNat 64 j = addr := by
  let i := addr.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := addr.isLt; omega
  have exact : r.base.toNat + i = addr.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt addr.isLt]

theorem call_jump {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (before : Cursor p initial base 26 s) :
    let t := put (put (put s .nextPC (target base)) .x1 (resume base)) .PC (target base)
    Replay base (link initial) s [callerEvent base 26] t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (target base) ∧ t.regs.get? .x1 = some (resume base) := by
  let next := put s .nextPC (resume base)
  have nextFrame := before.frame.put .nextPC (resume base) rfl
  have atPC : next.regs.get? .PC = some (sitePC base 26) := prepared_read _ (by decide) before.pc
  have aligned := halfword_aligned_of_toNat (target base) (by have := target_even entry; omega)
  have address : sitePC base 26 + (-10112#64) = target base := by
    change base + 64#64 + (-10112#64) = base - 10048#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have signed : ((-10112#21)).signExtend 64 = -10112#64 := rfl
  have outcome := jump_link (-10112#21) (sitePC base 26) (resume base) atPC (read_put _ _ _)
    (by rwa [signed, address]) (entry.platform.profile next nextFrame.stable).1
  have effect : (executeScalar (siteAt 26).scalar).run (put s .nextPC (fallPC base 26)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (target base)) .x1 (resume base)) := by
    have fall : fallPC base 26 = resume base := by change base + 64#64 + 4#64 = base + 68#64; rw [BitVec.add_assoc]; rfl
    rw [fall]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (-10112, .Regidx 1))).run next = _
    rw [signed, address] at outcome
    simpa only [next, put_replace] using outcome
  have step := retire_at entry before.frame (site_mem 26) before.pc effect
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  exact ⟨step, (((before.frame.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl),
    read_put _ _ _, (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)⟩

theorem invoke_compare {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (before : Cursor p initial base 26 s)
    (i : Nat) (listed : i < capacity) (left : s.regs.get? .x10 = some (candidateAddress (lookup initial) i))
    (right : s.regs.get? .x11 = some (needle initial)) (length : s.regs.get? .x12 = some 32#64) :
    ∃ t, Replay base (link initial) s ([callerEvent base 26] ++
      (Discv5.Model.ByteEqual.RISCV64.callTrace (target base) (candidateAddress (lookup initial) i)
        (needle initial) 32).map Event.child) t ∧ Cursor p initial base 27 t ∧
      t.regs.get? .x10 = some (Discv5.Reference.byteEqual (slotData p initial i) (request p initial) 32) ∧
      t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  let u := put (put (put s .nextPC (target base)) .x1 (resume base)) .PC (target base)
  obtain ⟨jump, frame, pc, ra⟩ := call_jump entry before
  change u.regs.get? .PC = some (target base) at pc
  change u.regs.get? .x1 = some (resume base) at ra
  have register (r : Register) (notPC : r ≠ .PC) (notLink : r ≠ .x1) (notNext : r ≠ .nextPC) :
      u.regs.get? r = s.regs.get? r := by
    unfold u
    rw [read_put_other _ .PC r _ notPC, read_put_other _ .x1 r _ notLink, read_put_other _ .nextPC r _ notNext]
  have a0 := (register .x10 (by decide) (by decide) (by decide)).trans left
  have a1 := (register .x11 (by decide) (by decide) (by decide)).trans right
  have a2 := (register .x12 (by decide) (by decide) (by decide)).trans length
  have sp := (register .x2 (by decide) (by decide) (by decide)).trans before.stackReg
  let leftLoan : Region := ⟨candidateAddress (lookup initial) i, 32⟩
  have input (a : Address) (member : leftLoan.Contains a ∨ (needleLoan initial).Contains a) :
      InputData initial a := by
    rcases member with leftMember | rightMember
    · obtain ⟨j, hj, eq⟩ := loan_offset leftMember
      exact .inl (eq ▸ id_span entry listed j hj)
    · exact .inr rightMember
  have environment : Discv5.Model.ByteEqual.RISCV64.ReplayEnvironment (view p u) u (target base) leftLoan
      (needleLoan initial) := by
    refine ⟨?_, callee_loaded entry frame, entry.calleeValid, by have := target_even entry; omega⟩
    refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t preserved
      have ⟨compressed, pads, _, _⟩ := entry.platform.profile t (child_inherits frame preserved).stable
      exact ⟨compressed, pads⟩
    · intro t preserved addr width allowed covered
      have grant := (entry.platform.fetchRam t (child_inherits frame preserved).stable addr width allowed (.inr covered)).ordinary
      have mappingSame : view p u = view p t := by unfold view; rw [preserved.memory]
      rw [mappingSame]
      exact grant
    · intro t preserved addr covered
      have grant := (entry.platform.idsRam t (child_inherits frame preserved).stable addr (input addr covered)).ordinary
      have mappingSame : view p u = view p t := by unfold view; rw [preserved.memory]
      rw [mappingSame]
      exact grant
    · intro t preserved addr covered
      exact entry.platform.readAddress t (child_inherits frame preserved).stable addr (.inl (input addr covered))
    · obtain ⟨status, _, known, mprv, _⟩ := entry.platform.dataProfile u frame.stable
      exact ⟨status, known, mprv⟩
    · intro t preserved
      obtain ⟨_, mode, _, _, h⟩ := entry.platform.dataProfile t (child_inherits frame preserved).stable
      exact ⟨mode, h⟩
    · exact fun addr inside => entry.platform.execGrant _ (.inr inside)
    · exact fun addr inside => entry.platform.readGrant _ (.inl (input addr inside))
  have leftValid : leftLoan.Valid := id_valid entry listed
  have resumeEven : Sail.BitVec.access (resume base) 0 = 0#1 := site_even entry 27
  have readable : Discv5.Model.ByteEqual.RISCV64.readableTail (candidateAddress (lookup initial) i)
      (needle initial) 32 leftLoan (needleLoan initial) := by
    intro k inside
    exact ⟨.inl (by simpa [leftLoan] using address_span leftValid (off := 0) (width := 32) (by decide : 0 + 32 ≤ 32) k inside),
      .inr (by simpa [needleLoan] using address_span entry.needleValid (off := 0) (width := 32) (by decide : 0 + 32 ≤ 32) k inside)⟩
  obtain ⟨t, run, _, returned, _⟩ := Discv5.Model.ByteEqual.RISCV64.replay_call environment pc _ _ 32#64 _
    a0 a1 a2 ra resumeEven readable
  have uPC : Discv5.Model.ByteEqual.RISCV64.pc u = target base := by simp [Discv5.Model.ByteEqual.RISCV64.pc, pc]
  have uLink : Discv5.Model.ByteEqual.RISCV64.link u = resume base := by simp [Discv5.Model.ByteEqual.RISCV64.link, ra]
  have uLeft : Discv5.Model.ByteEqual.RISCV64.left u = candidateAddress (lookup initial) i := by simp [Discv5.Model.ByteEqual.RISCV64.left, a0]
  have uRight : Discv5.Model.ByteEqual.RISCV64.right u = needle initial := by simp [Discv5.Model.ByteEqual.RISCV64.right, a1]
  have uCount : Discv5.Model.ByteEqual.RISCV64.remaining u = 32#64 := by simp [Discv5.Model.ByteEqual.RISCV64.remaining, a2]
  let trace := Discv5.Model.ByteEqual.RISCV64.callTrace (target base) (candidateAddress (lookup initial) i) (needle initial) 32
  have checked : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p u) u := by
    refine ⟨?_, ?_, uPC.symm ▸ pc, uLeft.symm ▸ a0, uRight.symm ▸ a1, uCount.symm ▸ a2, uLink.symm ▸ ra,
      ?_, ?_, ⟨(stack initial).base, sp, ?_⟩, uLink.symm ▸ resumeEven, ?_, ?_⟩
    · unfold Discv5.Requirements.ByteEqual.RISCV64.leftExtent Discv5.Requirements.ByteEqual.RISCV64.rightExtent
        Discv5.Requirements.ByteEqual.RISCV64.count
      rw [uPC, uLeft, uRight, uCount]
      exact environment
    · rw [uPC]
      exact target_even entry
    · unfold Discv5.Requirements.ByteEqual.RISCV64.leftExtent Discv5.Requirements.ByteEqual.RISCV64.count
      rw [uLeft, uCount]
      exact leftValid
    · unfold Discv5.Requirements.ByteEqual.RISCV64.rightExtent Discv5.Requirements.ByteEqual.RISCV64.count
      rw [uRight, uCount]
      exact entry.needleValid
    · rw [stack_nat entry]
      have room := entry.stackLower
      have aligned := entry.stackAligned
      omega
    · change p.executable (Discv5.Model.ByteEqual.RISCV64.link u)
      rw [uLink]
      apply entry.platform.execGrant _ ∘ Or.inl
      have inside := body_span entry.callerValid (off := 68) (width := 1) (by decide) 0 (by decide)
      simpa [resume] using inside
    · intro site member equal
      rw [uLink, uPC] at equal
      have inCaller : (callerCode base).Contains (resume base) := by
        simpa [resume] using body_span entry.callerValid (off := 68) (width := 1) (by decide) 0 (by decide)
      have inCallee : (calleeCode base).Contains (target base + BitVec.ofNat 64 site.offset) := by
        have lim := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
        change site.offset + 4 ≤ 36 at lim
        have h := address_span entry.calleeValid (off := site.offset) (width := 1) (by change site.offset + 1 ≤ 36; omega) 0 (by decide)
        simpa [calleeCode] using h
      exact entry.codeApart _ inCallee (equal ▸ inCaller)
  have done : Discv5.Requirements.ByteEqual.RISCV64.Completed u t trace := ⟨uPC.symm ▸ run.raw, uLink.symm ▸ returned⟩
  obtain ⟨returnPC, kept⟩ := callee.abi (view p u) u t trace checked done
  have answer := callee.reference (view p u) u t trace checked done
  have outFrame := child_inherits frame kept
  have away : target base ≠ link initial := fun eq => entry.linkApart.1 (.inr (eq ▸ callee_base_inside entry))
  have step : Replay base (link initial) u (trace.map Event.child) t := by
    simpa only [List.append_nil] using
      (Replay.compare pc away done returned (Replay.done (base := base) (stop := link initial) t))
  refine ⟨t, jump.append step, ⟨returned, outFrame, (kept.registers .x2 rfl).trans sp,
    kept.memory.trans before.spills⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Discv5.Requirements.ByteEqual.RISCV64.referenceResult Discv5.Requirements.ByteEqual.RISCV64.count at answer
    rw [uLeft, uRight, uCount] at answer
    refine answer.trans (congrArg some ?_)
    unfold Discv5.Reference.byteEqual
    congr 1
    apply propext
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    have l := data_unchanged entry frame (.inl (id_span entry listed j hj))
    have r := data_unchanged entry frame (.inr (address_span entry.needleValid (off := 0)
      (width := 32) (by decide : 0 + 32 ≤ 32) j hj))
    change (view p u).byteAt (candidateAddress (lookup initial) i + BitVec.ofNat 64 j) = slotData p initial i j at l
    simp only [needleLoan, BitVec.add_zero] at r
    change (view p u).byteAt (needle initial + BitVec.ofNat 64 j) = request p initial j at r
    rw [l, r]
  all_goals exact (kept.registers _ rfl).trans (register _ (by decide) (by decide) (by decide))

end Discv5.CandidateFind.RISCV64
