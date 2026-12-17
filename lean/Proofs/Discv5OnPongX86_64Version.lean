import Proofs.Discv5OnPongX86_64Widths
namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def familyValue (pos : Address) : Address := if pos = 4#64 then 4 else 6

def familyState (base pos : Address) (s : Cpu) :=
  let t := {s with flags := Flags.sub .q pos 4 s.flags, rip := sitePC base 65}
  movePC t .rax (familyValue pos) (sitePC base 66)

def familyTrace (base : Address) := [event base 64,event base 65]

theorem family_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) (count : s.regs.r14 = pos)
    (four : s.regs.rax = 4#64) (six : s.regs.rcx = 6#64) :
    Replay initial.rip (continuation initial) s (familyTrace initial.rip) (familyState initial.rip pos s) ∧
      Cursor initial 66 (familyState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 4 s.flags, rip := sitePC initial.rip 65}
  have op : instructionAt 64 = ⟨.bin .cmp .q (.reg .r14) (.imm 4),4⟩ := rfl
  have effect : step (instructionAt 64) s = t := by
    rw [op,step_cmp_reg_imm .q .r14 4 cur.live,cur.pc,site_add _ 64 65 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 64) = event initial.rip 64 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 65 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (pos == 4#64) := sub_zf pos 4 s.flags
  have mov : instructionAt 65 = ⟨.cmov .ne .q .rax (.reg .rcx),4⟩ := rfl
  have pick : (if !t.flags.zf then 6#64 else 4#64) = familyValue pos := by
    rw [z]
    by_cases h : pos = 4#64 <;> simp [familyValue,h]
  have exec : step (instructionAt 65) t = familyState initial.rip pos s := by
    rw [mov]
    simp only [step,Cpu.stopped,ct.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Cc.eval, Cpu.readOperand, Cpu.getReg, Regs.get]
    rw [show t.regs.rcx = 6#64 from six,show t.regs.rax = 4#64 from four,
      show Value.trunc .q 6#64 = 6#64 from rfl,show Value.trunc .q 4#64 = 4#64 from rfl]
    rw [pick,ct.pc,site_add _ 65 66 _ rfl]
    simp [Cpu.setReg,Value.writeView,Cpu.setRip,movePC,familyState,t]
  have obs2 : observe t (instructionAt 65) = event initial.rip 65 := by
    rw [mov]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) ct.pc
  exact ⟨(cur.instruction entry effect obs).append (ct.instruction entry exec obs2),rfl,cur.live,cur.image⟩

end Discv5.OnPong.X86_64
