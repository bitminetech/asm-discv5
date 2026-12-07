import Proofs.Discv5ChallengeFindX86_64Prepare

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def usable (s : Cpu) (i : Nat) : Bool :=
  ((slotData s i).sent != 0#64) && !(expired (clock s) (slotData s i))

theorem usable_not_expired {s : Cpu} {i : Nat} (live : usable s i = true) :
    expired (clock s) (slotData s i) = false := by
  have h := (Bool.and_eq_true_iff.mp live).2
  cases ex : expired (clock s) (slotData s i)
  · rfl
  · simp [ex] at h

def sentEvent (s : Cpu) (site : Site) (i : Nat) : Access :=
  readEvent s.rip site (sentAddress s i) 8

def sentAfter (s : Cpu) (m : Mem) (i : Nat) : Mem :=
  if expired (clock s) (slotData s i) then clearSent s m i else m

def expiryTrace (s : Cpu) (i : Nat) : List Access :=
  [sentEvent s 18 i, event s.rip 19, event s.rip 20] ++
    if (slotData s i).sent = 0#64 then []
    else [event s.rip 21, readEvent s.rip 22 (spillAddress s 8) 8, event s.rip 23] ++
      if expired (clock s) (slotData s i) then [writeEvent s.rip 24 (sentAddress s i), event s.rip 25] else []

theorem LoopState.same {initial s t : Cpu} {i j : Site} {index count : Nat}
    (old : LoopState initial s i index count) (cursor : Cursor initial j t)
    (rbx : t.regs.rbx = s.regs.rbx) (rbp : t.regs.rbp = s.regs.rbp)
    (slot : t.regs.r12 = s.regs.r12) (ct : t.regs.r13 = s.regs.r13) (rsp : t.regs.rsp = s.regs.rsp)
    (clock : t.mem.readSize .q (spillAddress initial 8) = s.mem.readSize .q (spillAddress initial 8))
    (fallback : t.mem.readSize .q (spillAddress initial 9) = s.mem.readSize .q (spillAddress initial 9)) :
    LoopState initial t j index count :=
  ⟨cursor, rbx.trans old.needle, rbp.trans old.endpoint, slot.trans old.slot, ct.trans old.count, rsp.trans old.stack,
    clock.trans old.clock, fallback.trans old.fallback⟩

theorem sub_carry (left right : Address) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  have mask (x : Address) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]

theorem above (left right : Address) (flags : Flags) :
    Cc.a.eval (Flags.sub .q left right flags) = decide (right.toNat < left.toNat) := by
  change (!(Flags.sub .q left right flags).cf && !(Flags.sub .q left right flags).zf) = _
  rw [sub_carry, Discv5.IPLAN.X86_64.sub_zf_q]
  by_cases eq : left = right
  · subst right
    simp
  · have ne : left.toNat ≠ right.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
    rw [beq_eq_false_iff_ne.mpr eq]
    by_cases below : left.toNat < right.toNat
    · simp [below, show ¬ right.toNat < left.toNat by omega]
    · simp [below, show right.toNat < left.toNat by omega]

private theorem expiry_after_test {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    {i count : Nat} (listed : i < slotCount) (ready : LoopState initial s 21 i count)
    (stamp : s.regs.rax = (slotData initial i).sent) (nonzero : (slotData initial i).sent ≠ 0#64) :
    ∃ t, Replay initial.rip (continuation initial) s
      ([event initial.rip 21, readEvent initial.rip 22 (spillAddress initial 8) 8, event initial.rip 23] ++
       if expired (clock initial) (slotData initial i) then
         [writeEvent initial.rip 24 (sentAddress initial i), event initial.rip 25] else []) t ∧
      LoopState initial t (if usable initial i then 26 else 49) i count ∧
      t.regs.r14 = s.regs.r14 ∧ t.mem = sentAfter initial s.mem i := by
  obtain ⟨plus, c22⟩ := ready.cursor.arithmeticAt (j := 22) entry .add (.inl rfl) .rax 1000 6 rfl rfl
  let u := arithmetic s .add .rax 1000 (sitePC initial.rip 22)
  have compareInput : u.regs.rax = (slotData initial i).sent + timeout := by
    change s.regs.rax + 1000#64 = _
    rw [stamp]
    rfl
  have stackWord : u.regs.rsp + 8#64 = spillAddress initial 8 := by
    change s.regs.rsp + 8#64 = _
    rw [ready.stack, ← spill_one_less initial 8]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨compare, c23⟩ := c22.cmpMemoryAt (j := 23) entry .rax .rsp 8 5 false rfl rfl
  let flags := rankFlags u u.regs.rax (u.mem.readSize .q (u.regs.rsp + 8#64)) (sitePC initial.rip 23)
  have path : Replay initial.rip (continuation initial) u
      [readEvent initial.rip 22 (spillAddress initial 8) 8] flags := by
    exact congrArg (fun a => [readEvent initial.rip 22 a 8]) stackWord ▸ compare
  have hi : Cc.a.eval flags.flags = usable initial i := by
    change Cc.a.eval (Flags.sub .q u.regs.rax (s.mem.readSize .q (u.regs.rsp + 8#64)) u.flags) = _
    rw [above, compareInput, stackWord, ready.clock]
    unfold usable expired
    change decide ((clock initial + 1#64).toNat < ((slotData initial i).sent + timeout).toNat) =
      (((slotData initial i).sent != 0#64) &&
        !(((slotData initial i).sent != 0#64) &&
          !decide ((clock initial + 1#64).toNat < ((slotData initial i).sent + timeout).toNat)))
    have marked : ((slotData initial i).sent != 0#64) = true := by rw [bne, beq_eq_false_iff_ne.mpr nonzero]; rfl
    rw [marked]
    cases decide ((clock initial + 1#64).toNat < ((slotData initial i).sent + timeout).toNat) <;> rfl
  cases aged : expired (clock initial) (slotData initial i)
  · have live : usable initial i = true := by simp [usable, nonzero, aged]
    obtain ⟨go, c26⟩ := c23.branchAt (j := 26) entry .a 11 true rfl (hi.trans live) rfl
    refine ⟨flags.setRip (sitePC initial.rip 26), ?_, ?_, rfl, ?_⟩
    · simpa [aged, List.append_assoc] using plus.append (path.append go)
    · simpa only [live, Bool.true_eq, if_true] using ready.same c26 rfl rfl rfl rfl rfl rfl rfl
    · simp [sentAfter, aged, flags, rankFlags, u, arithmetic]
  · have dead : usable initial i = false := by simp [usable, aged]
    obtain ⟨go, c24⟩ := c23.branchAt (j := 24) entry .a 11 false rfl (hi.trans dead) rfl
    let before := flags.setRip (sitePC initial.rip 24)
    have addr : before.regs.get .r12 + 64#64 = sentAddress initial i := by
      change s.regs.r12 + 64#64 = _
      rw [ready.slot]
      rfl
    have cleared : StackFrame initial (before.mem.writeSize .q (before.regs.get .r12 + 64#64) 0) := by
      rw [addr]
      exact c24.frame.clear entry listed
    obtain ⟨stored, c25⟩ := c24.clearAt (j := 25) entry .r12 64 9 rfl rfl cleared
    obtain ⟨skip, c49⟩ := c25.jumpAt (j := 49) entry 75 rfl rfl
    let final := (writeWord before (before.regs.get .r12 + 64#64) 0 (sitePC initial.rip 25)).setRip (sitePC initial.rip 49)
    have finalMem : final.mem = clearSent initial s.mem i := by
      change s.mem.writeSize .q (before.regs.get .r12 + 64#64) 0 = _
      rw [addr]
      rfl
    have storedTrace : Replay initial.rip (continuation initial) before
        [writeEvent initial.rip 24 (sentAddress initial i)] _ :=
      congrArg (fun a => [writeEvent initial.rip 24 a]) addr ▸ stored
    refine ⟨final, ?_, ?_, rfl, ?_⟩
    · simpa [aged, List.append_assoc] using plus.append (path.append (go.append (storedTrace.append skip)))
    · simp only [dead, Bool.false_eq_true, if_false]
      exact ready.same c49 rfl rfl rfl rfl rfl
        (by rw [finalMem, clear_read_stack entry listed (by decide) (by decide)])
        (by rw [finalMem, clear_read_stack entry listed (by decide) (by decide)])
    · rw [finalMem]
      simp [sentAfter, aged]

theorem expiry {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i count : Nat}
    (listed : i < slotCount) (ready : LoopState initial s 18 i count)
    (untouched : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent) :
    ∃ t, Replay initial.rip (continuation initial) s (expiryTrace initial i) t ∧
      LoopState initial t (if usable initial i then 26 else 49) i count ∧
      t.regs.r14 = s.regs.r14 ∧ t.mem = sentAfter initial s.mem i := by
  obtain ⟨read, c19⟩ := ready.cursor.loadAt (j := 19) entry .rax .r12 64 5 rfl rfl
  let u := movePC s .rax (s.mem.readSize .q (s.regs.r12 + 64#64)) (sitePC initial.rip 19)
  have address : s.regs.r12 + 64#64 = sentAddress initial i := by rw [ready.slot]; rfl
  have word : u.regs.rax = (slotData initial i).sent := by
    change s.mem.readSize .q (s.regs.r12 + 64#64) = _
    rw [address]
    exact untouched
  have readSent : Replay initial.rip (continuation initial) s [sentEvent initial 18 i] u :=
    congrArg (fun p => [readEvent initial.rip 18 p 8]) address ▸ read
  obtain ⟨test, c20, zf⟩ := c19.testAt (j := 20) entry rfl rfl
  let v := testRax u (sitePC initial.rip 20)
  have tested : Cc.e.eval v.flags = ((slotData initial i).sent == 0#64) := by
    change v.flags.zf = _
    exact zf.trans (congrArg (· == 0#64) word)
  by_cases free : (slotData initial i).sent = 0#64
  · obtain ⟨branch, c49⟩ := c20.branchAt (j := 49) entry .e 99 true rfl (tested.trans (by rw [free]; rfl)) rfl
    have notExpired : expired (clock initial) (slotData initial i) = false := by simp [expired, free]
    refine ⟨v.setRip (sitePC initial.rip 49), ?_, ?_, rfl, ?_⟩
    · simpa [expiryTrace, free] using readSent.append (test.append branch)
    · simpa [usable, free] using ready.same c49 rfl rfl rfl rfl rfl rfl rfl
    · simp [sentAfter, notExpired, v, testRax, u, movePC]
  · obtain ⟨branch, c21⟩ := c20.branchAt (j := 21) entry .e 99 false rfl
      (tested.trans (beq_eq_false_iff_ne.mpr free)) rfl
    have next := ready.same c21 rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨t, path, last, spare, memory⟩ := expiry_after_test entry listed next word free
    refine ⟨t, ?_, last, spare, memory⟩
    simpa [expiryTrace, free, List.append_assoc] using readSent.append (test.append (branch.append path))

end Discv5.ChallengeFind.X86_64
