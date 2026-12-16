import Proofs.Discv5OnTalkReqX86_64Calls

namespace Discv5.OnTalkReq.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : Cpu}

def appended (base : Address) (s : Cpu) :=
  {s with mem := s.mem.writeSize .b s.regs.rax 128, rip := sitePC base 10}

def storeEvents (base addr : Address) : List Access := [⟨sitePC base 9,3,none,some (addr,1)⟩]

theorem append_empty (entry : SaveEntry initial) (cur : Cursor initial 9 s) :
    Replay initial.rip (continuation initial) s (storeEvents initial.rip s.regs.rax)
      (appended initial.rip s) := by
  apply cur.instruction entry
  · change step ⟨.mov .b (.mem (relative .rax 0)) (.imm 128),3⟩ s = _
    have stepEq : step ⟨.mov .b (.mem (relative .rax 0)) (.imm 128),3⟩ s =
        {s with mem := s.mem.writeSize .b s.regs.rax 128, rip := s.rip+3} := by
      simp [step,Cpu.stopped,cur.live,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,Value.trunc,Size.mask,
        relative,Ea.addr,Ea.offset,Regs.get]
    rw [stepEq,cur.pc,site_add _ 9 10 3 rfl]
    rfl
  · change (⟨s.rip,3,none,some ((relative .rax 0).addr s (s.rip+3),1)⟩ : Access) = _
    simp [Ea.addr,Ea.offset,relative,Regs.get,cur.pc]

def replyCall (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdx := s.regs.rax + 1, rdi := s.regs.r15, rsi := 6}}
  (t.push .q (sitePC base 14)).setRip (childPC base .reply)

def replyEvents (base sp : Address) : List Access :=
  [event base 10,event base 11,event base 12,⟨sitePC base 13,5,none,some (sp-8,8)⟩]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 10 s)
    (valid : canonical (childPC initial.rip .reply) = true) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip s.regs.rsp)
      (replyCall initial.rip s) := by
  obtain ⟨p,c⟩ := cur.leaAt (j := 11) entry .rdx .rax 1 4 rfl rfl
  obtain ⟨q,d⟩ := c.moveAt (j := 12) entry .rdi .r15 3 rfl rfl
  have next {t : Cpu} (u : Cursor initial 12 t) :
      let v := movePC t .rsi 6 (sitePC initial.rip 13)
      Replay initial.rip (continuation initial) t [event initial.rip 12] v ∧ Cursor initial 13 v := by
    refine ⟨u.instruction entry ?_ ?_,rfl,u.live,u.image⟩
    · change step ⟨.mov .d (.reg .rsi) (.imm 6),5⟩ t = _
      rw [step_mov_reg_imm .d .rsi 6 u.live,u.pc,site_add _ 12 13 5#64 rfl]
      rfl
    · exact congrArg (fun a => (⟨a,5,none,none⟩ : Access)) u.pc
  obtain ⟨r,e⟩ := next d
  have f := e.call (j := 14) entry .reply (-314) rfl rfl rfl valid
  simpa only [replyCall,movePC,Regs.get,Regs.set] using p.append (q.append (r.append f))

end Discv5.OnTalkReq.X86_64
