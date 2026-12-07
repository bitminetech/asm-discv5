import Proofs.Discv5CandidateFindX86_64Prepare
import Proofs.Discv5CandidateFindX86_64Call

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (spillAddress)

def probeTrace (s : Cpu) (i : Nat) : List Access :=
  [event s.rip 12, event s.rip 13, event s.rip 14, event s.rip 15, event s.rip 16,
    ⟨sitePC s.rip 17, 5, none, some (spillAddress s 8, 8)⟩] ++
    compareEvents s.rip (slotAddress (lookup s) i) (needle s) (spillAddress s 8) ++
    [event s.rip 18, event s.rip 19] ++
    if idMatches (request s) (slotData s) i then [event s.rip 22, event s.rip 23]
    else [event s.rip 20, event s.rip 21]

theorem probe {a : Authority} {initial s : Cpu} (callee : CheckedCompare)
    (entry : Entry a initial) {i : Nat} (listed : i < count initial) (start : LoopState initial s 12 i) :
    ∃ t, Replay initial.rip (continuation initial) s (probeTrace initial i) t ∧
      if idMatches (request initial) (slotData initial) i then
        Cursor initial 25 t ∧ t.regs.rsp = spillAddress initial 7 ∧ t.regs.rax = slotAddress (lookup initial) i
      else LoopState initial t 10 (i + 1) := by
  have bounded : i < capacity := Nat.lt_of_lt_of_le listed entry.countLimit
  let u := retire 12 s
  have e12 := scaleIndex s start.cursor.live
  have p12 : Replay initial.rip (continuation initial) s [event initial.rip 12] u ∧ Cursor initial 13 u :=
    e12.atSite entry start.cursor rfl (start.cursor.pc ▸ site_add initial.rip 12 13 4 (by decide))
      (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) start.cursor.pc)
  let v := retire 13 u
  have e13 := addressIndex u p12.2.live
  have p13 : Replay initial.rip (continuation initial) u [event initial.rip 13] v ∧ Cursor initial 14 v :=
    e13.atSite entry p12.2 rfl (p12.2.pc ▸ site_add initial.rip 13 14 5 (by decide))
      (congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) p12.2.pc)
  have ptr : v.regs.r13 = slotAddress (lookup initial) i := by
    rw [e13.regs, e12.regs]
    change s.regs.rbx + (Value.imulPair .q s.regs.r12 112#64).1 + 56#64 = _
    rw [start.indexReg, start.tableReg, product i bounded, BitVec.add_assoc]
    unfold slotAddress arrayOffset slotSize
    rw [BitVec.add_comm (BitVec.ofNat 64 (i * 112)) 56#64, ← BitVec.ofNat_add]
  have p14 := p13.2.moveAt (j := 15) entry .rdi .r13 3 rfl (by decide)
  have p15 := p14.2.moveAt (j := 16) entry .rsi .rbp 3 rfl (by decide)
  have p16 := p15.2.immAt (j := 17) entry .rdx 32 5 rfl (by decide)
  let before := movePC (movePC (movePC v .rdi v.regs.r13 (sitePC initial.rip 15)) .rsi v.regs.rbp
    (sitePC initial.rip 16)) .rdx 32 (sitePC initial.rip 17)
  have setupStack : before.regs.rsp = spillAddress initial 7 := by
    change v.regs.rsp = _
    rw [e13.regs, e12.regs]
    exact start.stackPtr
  have setupNeedle : before.regs.rsi = needle initial := by
    change v.regs.rbp = _
    rw [e13.regs, e12.regs]
    exact start.needleReg
  obtain ⟨c, called, after, sp, result, rb, bp, idx, address⟩ :=
    invoke_compare callee entry p16.2 i bounded setupStack (show before.regs.rdi = _ from ptr) setupNeedle
      (show before.regs.rdx = 32#64 from rfl)
  obtain ⟨e18, zero⟩ := checkResult c after.live
  let d := retire 18 c
  have p18 : Replay initial.rip (continuation initial) c [event initial.rip 18] d ∧ Cursor initial 19 d :=
    e18.atSite entry after rfl (after.pc ▸ site_add initial.rip 18 19 3 (by decide))
      (congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) after.pc)
  have b : Discv5.Reference.byteEqual (slotData initial i) (request initial) 32 = 0 ∨
      Discv5.Reference.byteEqual (slotData initial i) (request initial) 32 = 1 := by
    unfold Discv5.Reference.byteEqual
    split <;> simp
  have control : Cc.ne.eval d.flags = idMatches (request initial) (slotData initial) i := by
    change (!d.flags.zf) = _
    rw [zero, result]
    unfold idMatches identifierSize
    rcases b with n | y
    · change Discv5.Reference.byteEqual (slotData initial i) (request initial) 32 = 0#64 at n
      rw [n]
      decide
    · change Discv5.Reference.byteEqual (slotData initial i) (request initial) 32 = 1#64 at y
      rw [y]
      decide
  have head := p12.1.append (p13.1.append (p14.1.append (p15.1.append (p16.1.append (called.append p18.1)))))
  by_cases matched : idMatches (request initial) (slotData initial) i = true
  · have p19 := p18.2.branchAt (j := 22) entry .ne 5 true rfl (control.trans matched) (by decide)
    have p22 := p19.2.moveAt (j := 23) entry .rax .r13 3 rfl (by decide)
    have p23 := p22.2.jumpAt (j := 25) entry 2 rfl (by decide)
    refine ⟨(movePC (d.setRip (sitePC initial.rip 22)) .rax d.regs.r13 (sitePC initial.rip 23)).setRip
      (sitePC initial.rip 25), ?_, ?_⟩
    · simpa [probeTrace, matched, List.append_assoc] using head.append (p19.1.append (p22.1.append p23.1))
    · rw [if_pos matched]
      refine ⟨p23.2, ?_, ?_⟩
      · change d.regs.rsp = _
        rw [e18.regs]
        exact sp
      · change d.regs.r13 = _
        rw [e18.regs, address]
        exact ptr
  · have neg := Bool.eq_false_iff.mpr matched
    have p19 := p18.2.branchAt (j := 20) entry .ne 5 false rfl (control.trans neg) (by decide)
    let e := d.setRip (sitePC initial.rip 20)
    let f := retire 20 e
    have e20 := nextIndex e p19.2.live
    have p20 : Replay initial.rip (continuation initial) e [event initial.rip 20] f ∧ Cursor initial 21 f :=
      e20.atSite entry p19.2 rfl (p19.2.pc ▸ site_add initial.rip 20 21 3 (by decide))
        (congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) p19.2.pc)
    have p21 := p20.2.jumpAt (j := 10) entry (-41) rfl (by decide)
    refine ⟨f.setRip (sitePC initial.rip 10), ?_, ?_⟩
    · simpa [probeTrace, matched, List.append_assoc] using head.append (p19.1.append (p20.1.append p21.1))
    · rw [if_neg matched]
      refine ⟨p21.2, ?_, ?_, ?_, ?_⟩
      · change f.regs.rsp = _
        rw [e20.regs]
        change d.regs.rsp = _
        rw [e18.regs]
        exact sp
      · change f.regs.rbx = _
        rw [e20.regs]
        change d.regs.rbx = _
        rw [e18.regs, rb]
        change v.regs.rbx = _
        rw [e13.regs, e12.regs]
        exact start.tableReg
      · change f.regs.rbp = _
        rw [e20.regs]
        change d.regs.rbp = _
        rw [e18.regs, bp]
        change v.regs.rbp = _
        rw [e13.regs, e12.regs]
        exact start.needleReg
      · change f.regs.r12 = _
        rw [e20.regs]
        change d.regs.r12 + 1#64 = _
        rw [e18.regs, idx]
        change v.regs.r12 + 1#64 = _
        rw [e13.regs, e12.regs]
        change s.regs.r12 + 1#64 = _
        rw [start.indexReg, ← BitVec.ofNat_add]

end Discv5.CandidateFind.X86_64
