import Proofs.Discv5LookupAdvanceX86_64Emit

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def outstandingNext (active held : Address) : Site :=
  if !((active ||| held) == 0#64) then 67 else 62

def combine (s : Cpu) (dst : GPR) (v pc : Address) : Cpu :=
  {s with
    regs := s.regs.set dst v
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

def outstandingTrace (base : Address) := [event base 59,event base 60,event base 61]
def outstandingState (base active held : Address) (s : Cpu) :=
  let t := movePC s .rax active (sitePC base 60)
  combine t .rax (active ||| held) (sitePC base (outstandingNext active held))

theorem outstanding_run {initial s : Cpu} {active held : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 59 s) (a : s.regs.rbp = active) (h : s.regs.r14 = held)
    (valid : canonical (sitePC initial.rip 67) = true) :
    Replay initial.rip (continuation initial) s (outstandingTrace initial.rip) (outstandingState initial.rip active held s) ∧
      Cursor initial (outstandingNext active held) (outstandingState initial.rip active held s) := by
  subst active held
  let t := movePC s .rax s.regs.rbp (sitePC initial.rip 60)
  let u := combine t .rax (s.regs.rbp ||| s.regs.r14) (sitePC initial.rip 61)
  obtain ⟨first,ct0⟩ := cur.moveAt (j := 60) entry .rax .rbp 3 rfl rfl
  have ct : Cursor initial 60 t := ct0
  have op : instructionAt 60 = ⟨.bin .or .q (.reg .rax) (.reg .r14),3⟩ := rfl
  have effect : step (instructionAt 60) t = u := by
    rw [op,step_or_reg_reg .q .rax .r14 ct.live,ct.pc,site_add _ 60 61 3#64 rfl]
    simp [combine,u,Cpu.getReg,Value.writeView_q,Value.trunc_q,Regs.get,t,movePC,Regs.set]
  have second : Replay initial.rip (continuation initial) t [event initial.rip 60] u :=
    ct.instruction entry effect rfl
  have cu : Cursor initial 61 u := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.ne.eval u.flags = (!((s.regs.rbp ||| s.regs.r14) == 0#64)) := by
    change (!u.flags.zf) = _
    simp [u,combine,Flags.logic,Flags.fromResult,Value.isZero]
  have branch := cu.selectAt (yes := 67) (no := 62) entry 2 .ne 23 _ rfl z rfl rfl valid
  exact ⟨first.append (second.append branch.1),branch.2⟩

end Discv5.LookupAdvance.X86_64
