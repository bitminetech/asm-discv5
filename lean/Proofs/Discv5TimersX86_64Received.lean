import Proofs.Discv5TimersX86_64Deadlines
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def answerCode (v : BitVec 8) : Address := if v == 0#8 then 0 else 1

open Discv5.ChallengeFind.X86_64 (relative)

def receivedState (base : Address) (v : BitVec 8) (s : Cpu) :=
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC base 18}
  movePC t .rdx (answerCode v) (sitePC base 19)

theorem received_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (arg : s.regs.rbp = slot) (word : s.mem.read (slot+137) = v)
    (cleared : s.regs.rdx = 0) :
    Replay initial.rip (continuation initial) s [readEvent initial.rip 17 (slot+137) 1,event initial.rip 18]
      (receivedState initial.rip v s) ∧ Cursor initial 19 (receivedState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC initial.rip 18}
  have op : instructionAt 17 = ⟨.bin .cmp .b (.mem (relative .rbp 137)) (.imm 0),7⟩ := rfl
  have addr : s.regs.get .rbp = slot := arg
  have value : s.mem.readSize .b (slot+137) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+137)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 17) s = t := by
    rw [op,step_cmp_mem_imm .b _ 0 cur.live rfl,relative_addr,addr,value,cur.pc,site_add _ 17 18 _ rfl]
    rfl
  have obs : observe s (instructionAt 17) = readEvent initial.rip 17 (slot+137) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 18 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := by
    exact (by decide +kernel : ∀ w : BitVec 8,
      ((w.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (w == 0#8)) v
  have code : instructionAt 18 = ⟨.setcc .ne (.reg .rdx),3⟩ := rfl
  have write : step (instructionAt 18) t = receivedState initial.rip v s := by
    rw [code]
    have zero : t.regs.rdx = 0 := cleared
    simp only [step,Cpu.stopped,ct.live,Op.lockIllegal,Op.anyLocked,Op.lockable,
      Operand.locked,Bool.false_and,Bool.not_false,reduceCtorEq,↓reduceIte]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Cc.eval,Cpu.writeOperand,
      Cpu.setReg,Regs.get,zero,z,ct.pc,site_add _ 18 19 3#64 rfl]
    unfold receivedState answerCode
    cases v == 0#8 <;> rfl
  have obs2 : observe t (instructionAt 18) = event initial.rip 18 := by
    rw [code]
    exact congrArg (fun p => (⟨p,3,none,none⟩ : Access)) ct.pc
  exact ⟨a.append (ct.instruction entry write obs2),rfl,cur.live,cur.image⟩

end Discv5.Timers.X86_64
