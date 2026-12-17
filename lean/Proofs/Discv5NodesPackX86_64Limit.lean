import Proofs.Discv5NodesPackX86_64Local

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.ChallengeFind.X86_64 (relative sub_carry)

def limitTarget (sum : Address) : Site := if 1000 < sum.toNat then 26 else 23
def limitTrace (base sp : Address) := [readEvent base 20 (sp+8) 8,event base 21,event base 22]

def added (base sum : Address) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rdx sum, rip := sitePC base 21,
           flags := Flags.add .q s.regs.rdx (s.mem.readSize .q (s.regs.rsp+8)) s.flags }

def checked (base sum : Address) (s : Cpu) : Cpu :=
  let t := added base sum s
  {t with flags := Flags.sub .q sum 1000 t.flags, rip := sitePC base (limitTarget sum)}

private theorem above (sum : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q sum 1000 f) = decide (1000 < sum.toNat) := by
  have zero : (Flags.sub .q sum 1000 f).zf = (sum == 1000#64) := by
    have mask (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
      mask]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have := congrArg (· + 1000#64) h
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
    · intro h
      rw [h]
      rfl
  rw [Cc.eval, sub_carry, zero]
  apply Bool.eq_iff_iff.mpr
  simp
  rw [← BitVec.toNat_inj (x := sum) (y := 1000#64),show (1000#64).toNat = 1000 from rfl]
  omega

theorem limit_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 20 s)
    (valid : canonical (sitePC initial.rip 26) = true) :
    let sum := s.regs.rdx + s.mem.readSize .q (s.regs.rsp+8)
    Replay initial.rip (continuation initial) s (limitTrace initial.rip s.regs.rsp) (checked initial.rip sum s) ∧
      Cursor initial (limitTarget sum) (checked initial.rip sum s) := by
  let sum := s.regs.rdx + s.mem.readSize .q (s.regs.rsp+8)
  let t := added initial.rip sum s
  let u : Cpu := {t with flags := Flags.sub .q sum 1000 t.flags, rip := sitePC initial.rip 22}
  have effect : step (instructionAt 20) s = t := by
    change step ⟨.bin .add .q (.reg .rdx) (.mem (relative .rsp 8)),5⟩ s = _
    have lock : (Op.bin .add .q (.reg .rdx) (.mem (relative .rsp 8))).lockIllegal = false := rfl
    simp only [step, Cpu.stopped, cur.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
      Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask]
    rw [relative_addr,cur.pc,site_add _ 20 21 5#64 rfl]
    simp [Regs.get, wellFormed2, Operand.isMem, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand,
      Cpu.setReg, Value.writeView_q, Flags.addResult, t, added, sum,
      show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  have obs : observe s (instructionAt 20) = readEvent initial.rip 20 (s.regs.rsp+8) 8 := by
    change (⟨s.rip, 5, some ((relative .rsp 8).addr s (s.rip+5), 8), none⟩ : Access) = _
    rw [relative_addr,cur.pc]
    rfl
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 21 t := ⟨rfl,cur.live,cur.image⟩
  have cmp : step (instructionAt 21) t = u := by
    change step ⟨.bin .cmp .q (.reg .rdx) (.imm 1000),7⟩ t = _
    rw [step_cmp_reg_imm .q .rdx 1000 ct.live,ct.pc,site_add _ 21 22 _ rfl]
    simp [Cpu.getReg, u, t, added, Regs.get, Regs.set]
  have b := ct.instruction entry cmp (show observe t (instructionAt 21) = event initial.rip 21 from rfl)
  have c : Cursor initial 22 u := ⟨rfl,cur.live,cur.image⟩
  have pick : Cc.a.eval u.flags = decide (1000 < sum.toNat) := above _ _
  have step' : step (instructionAt 22) u = checked initial.rip sum s := by
    have ok (_ : Cc.a.eval u.flags = true) : canonical (u.rip + BitVec.ofNat 64 2 + 10) = true := by
      rw [c.pc,BitVec.add_assoc,site_add _ 22 26 _ rfl]
      exact valid
    change step ⟨.jcc .a 10,2⟩ u = u.setRip (sitePC initial.rip (limitTarget sum))
    rw [step_jcc .a 10 c.live ok,pick,limitTarget]
    by_cases h : 1000 < sum.toNat
    · rw [if_pos (by simp [h]),if_pos h,c.pc,BitVec.add_assoc,site_add _ 22 26 _ rfl]
      rfl
    · rw [if_neg (by simp [h]),if_neg h,c.pc,site_add _ 22 23 _ rfl]
      rfl
  have jump := c.instruction entry step' (show observe u (instructionAt 22) = event initial.rip 22 from rfl)
  exact ⟨a.append (b.append jump),rfl,cur.live,cur.image⟩

end Discv5.NodesPack.X86_64
