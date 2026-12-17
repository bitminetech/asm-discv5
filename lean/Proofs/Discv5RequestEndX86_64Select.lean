import Proofs.Discv5RequestEndX86_64Scale

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def replyCode (ok : Address) : Address := if ok == 0#64 then 3 else 2

def selecting (base : Address) (s : Cpu) :=
  let t := movePC s .rcx 3 (sitePC base 53)
  let u := movePC t .rdx 2 (sitePC base 54)
  testRbp u (sitePC base 55)

def selected (base ok : Address) (s : Cpu) :=
  movePC (selecting base s) .rcx (replyCode ok) (sitePC base 56)

def selectTrace (base : Address) := [event base 52,event base 53,event base 54,event base 55]

theorem select_run {initial s : Cpu} {ok : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 52 s) (arg : s.regs.rbp = ok) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (selected initial.rip ok s) ∧
      Cursor initial 56 (selected initial.rip ok s) := by
  let w := selecting initial.rip s
  obtain ⟨a,ct⟩ := cur.immAt (j := 53) entry .rcx 3 5 rfl rfl
  obtain ⟨b,cu⟩ := ct.immAt (j := 54) entry .rdx 2 5 rfl rfl
  obtain ⟨c,cw,z⟩ := cu.testStatus (j := 55) entry rfl rfl
  change w.flags.zf = (s.regs.rbp == 0#64) at z
  change Cursor initial 55 w at cw
  have op : instructionAt 55 = ⟨.cmov .ne .q .rcx (.reg .rdx),4⟩ := rfl
  have effect : step (instructionAt 55) w = selected initial.rip ok s := by
    have pick : (if !w.flags.zf then 2#64 else 3#64) = replyCode ok := by
      rw [z,arg]
      unfold replyCode
      cases ok == 0#64 <;> rfl
    rw [op]
    simp only [step,Cpu.stopped,cw.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Cc.eval, Cpu.readOperand, Cpu.getReg, Regs.get]
    have rcx : w.regs.rcx = 3#64 := rfl
    have rdx : w.regs.rdx = 2#64 := rfl
    rw [rcx,rdx,show Value.trunc .q 2#64 = 2#64 from rfl,show Value.trunc .q 3#64 = 3#64 from rfl]
    rw [pick,cw.pc,site_add _ 55 56 _ rfl]
    simp [Cpu.setReg,Value.writeView,Cpu.setRip,movePC,selected,w]
  have obs : observe w (instructionAt 55) = event initial.rip 55 := by
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cw.pc
  exact ⟨a.append (b.append (c.append (cw.instruction entry effect obs))),rfl,cur.live,cur.image⟩

end Discv5.RequestEnd.X86_64
