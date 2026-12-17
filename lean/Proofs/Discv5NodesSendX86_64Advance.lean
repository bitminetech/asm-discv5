import Proofs.Discv5NodesSendX86_64Branch

namespace Discv5.NodesSend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : Cpu}

def beginLoop (base : Address) (s : Cpu) := movePC s .r14 s.regs.rax (sitePC base 21)

theorem begin_loop (entry : SaveEntry initial) (c : Cursor initial 20 s) :
    Replay initial.rip (continuation initial) s [event initial.rip 20] (beginLoop initial.rip s) ∧
      Cursor initial 21 (beginLoop initial.rip s) :=
  c.moveAt (j := 21) entry .r14 .rax 3 rfl rfl

open Discv5.ChallengeFind.X86_64 (increment)

def nextLoop (base : Address) (s : Cpu) :=
  increment (movePC s .r14 s.regs.rax (sitePC base 30)) .rbx (sitePC base 21)

def nextTrace (base : Address) := [event base 29,event base 30,event base 31]

theorem next_loop (entry : SaveEntry initial) (c : Cursor initial 29 s)
    (valid : canonical (sitePC initial.rip 21) = true) :
    Replay initial.rip (continuation initial) s (nextTrace initial.rip) (nextLoop initial.rip s) ∧
      Cursor initial 21 (nextLoop initial.rip s) := by
  let t := movePC s .r14 s.regs.rax (sitePC initial.rip 30)
  let u := increment t .rbx (sitePC initial.rip 31)
  obtain ⟨a,ct⟩ := c.moveAt (j := 30) entry .r14 .rax 3 rfl rfl
  change Cursor initial 30 t at ct
  have step1 : step (instructionAt 30) t = u := by
    change step ⟨.un .inc .q (.reg .rbx),3⟩ t = _
    rw [step_inc_reg .q .rbx ct.live,ct.pc,site_add _ 30 31 3#64 rfl]
    simp [u,increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  have b := ct.instruction entry step1 (show observe t (instructionAt 30) = event initial.rip 30 from rfl)
  have cu : Cursor initial 31 u := ⟨rfl,c.live,c.image⟩
  have jump : step (instructionAt 31) u = nextLoop initial.rip s := by
    change step ⟨.jmp (.rel (-40)),2⟩ u = _
    have edge : u.rip + BitVec.ofNat 64 2 + (-40) = sitePC initial.rip 21 := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 31 21 _ rfl]
    rw [step_jmp_rel _ cu.live (by rw [edge]; exact valid),edge]
    rfl
  have d := cu.instruction entry jump (show observe u (instructionAt 31) = event initial.rip 31 from rfl)
  exact ⟨a.append (b.append d),rfl,c.live,c.image⟩

end Discv5.NodesSend.X86_64
