import Proofs.Discv5EntrySetX86_64Memory

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4500
set_option maxHeartbeats 900000

def keyExit : Ordering → Site
  | .lt => 35
  | .eq => 56
  | .gt => 40

def compared (s : Cpu) (base : Address) (site : Site) (sz : Size) (left right : GPR) : Cpu :=
  {s with rip := sitePC base site, flags := Flags.sub sz (s.getReg sz left) (s.getReg sz right) s.flags}

def boundsAdvance (base : Address) (s : Cpu) : Cpu :=
  if s.regs.r9 ≤ s.regs.rcx then (compared s base 23 .q .rcx .r9).setRip (sitePC base 33)
  else (compared (compared s base 23 .q .rcx .r9) base 25 .q .rcx .r12).setRip
    (sitePC base (if s.regs.r12 ≤ s.regs.rcx then keyExit .gt else 26))

def boundsEvents (base : Address) (s : Cpu) : List Event :=
  (if s.regs.r9 ≤ s.regs.rcx then [22,23] else [22,23,24,25]).map (marked base)

theorem key_bounds {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 22 s) :
    Replay initial.rip (continuation initial) s (boundsEvents initial.rip s) (boundsAdvance initial.rip s) := by
  let base := initial.rip
  let a := compared s base 23 .q .rcx .r9
  have first := cmp_at (j:=23) entry cursor .q .rcx .r9 3 rfl (by decide)
  have c : Cursor base 23 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have test : Cc.ae.eval a.flags = decide (s.regs.r9 ≤ s.regs.rcx) := by
    change Cc.ae.eval (Flags.sub .q (s.getReg .q .rcx) (s.getReg .q .r9) s.flags) = _
    rw [unsigned_at_least]
    simp only [Cpu.getReg, Value.trunc, Size.mask]
    change decide ((s.regs.r9 &&& 0xffffffffffffffff#64) ≤
      (s.regs.rcx &&& 0xffffffffffffffff#64)) = _
    simp only [show ∀ x : Address, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  by_cases left : s.regs.r9 ≤ s.regs.rcx
  · have done := branch_at (j:=33) entry c .ae 26 2 true rfl (test.trans (decide_eq_true_eq.mpr left)) (by decide)
    simpa only [boundsEvents, boundsAdvance, if_pos left] using first.append done
  · have b : Cursor base 24 (a.setRip (sitePC base 24)) := ⟨cursor.loaded,cursor.live,rfl⟩
    have next := branch_at (j:=24) entry c .ae 26 2 false rfl (test.trans (decide_eq_false_iff_not.mpr left)) (by decide)
    have second := cmp_at (j:=25) entry b .q .rcx .r12 3 rfl (by decide)
    let d := compared (a.setRip (sitePC base 24)) base 25 .q .rcx .r12
    have atGate : Cursor base 25 d := ⟨cursor.loaded,cursor.live,rfl⟩
    have condition : Cc.ae.eval d.flags = decide (s.regs.r12 ≤ s.regs.rcx) := by
      change Cc.ae.eval (Flags.sub .q (s.getReg .q .rcx) (s.getReg .q .r12) a.flags) = _
      rw [unsigned_at_least]
      simp only [Cpu.getReg, Value.trunc, Size.mask]
      change decide ((s.regs.r12 &&& 0xffffffffffffffff#64) ≤
        (s.regs.rcx &&& 0xffffffffffffffff#64)) = _
      simp only [show ∀ x : Address, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
    by_cases right : s.regs.r12 ≤ s.regs.rcx
    · have exit := branch_at (j:=40) entry atGate .ae 44 2 true rfl (condition.trans (decide_eq_true_eq.mpr right)) (by decide)
      simpa only [boundsEvents, boundsAdvance, if_neg left, if_pos right, keyExit] using
        first.append (next.append (second.append exit))
    · have more := branch_at (j:=26) entry atGate .ae 44 2 false rfl (condition.trans (decide_eq_false_iff_not.mpr right)) (by decide)
      simpa only [boundsEvents, boundsAdvance, if_neg left, if_neg right] using
        first.append (next.append (second.append more))

theorem length_exit {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 33 s) :
    let u := compared s initial.rip 34 .q .r9 .r12
    Replay initial.rip (continuation initial) s ([33,34].map (marked initial.rip))
      (u.setRip (sitePC initial.rip (if s.regs.r9 = s.regs.r12 then keyExit .eq else keyExit .lt))) := by
  let u := compared s initial.rip 34 .q .r9 .r12
  have compare := cmp_at (j:=34) entry cursor .q .r9 .r12 3 rfl (by decide)
  have start : Cursor initial.rip 34 u := ⟨cursor.loaded,cursor.live,rfl⟩
  have equal : Cc.e.eval u.flags = (s.regs.r9 == s.regs.r12) := by
    change (Flags.sub .q (s.getReg .q .r9) (s.getReg .q .r12) s.flags).zf = _
    rw [Discv5.IPLAN.X86_64.sub_zf_q]
    simp only [Cpu.getReg, Value.trunc, Size.mask]
    change ((s.regs.r9 &&& 0xffffffffffffffff#64) == (s.regs.r12 &&& 0xffffffffffffffff#64)) = _
    simp only [show ∀ x : Address, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  by_cases same : s.regs.r9 = s.regs.r12
  · rw [if_pos same]
    have chosen := branch_at (j:=56) entry start .e 95 2 true rfl (equal.trans (beq_iff_eq.mpr same)) (by decide)
    exact compare.append chosen
  · rw [if_neg same]
    have chosen := branch_at (j:=35) entry start .e 95 2 false rfl (equal.trans (beq_eq_false_iff_ne.mpr same)) (by decide)
    exact compare.append chosen

end Discv5.EntrySet.X86_64
