import Proofs.Discv5NodesPackX86_64Local

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (writeWord increment)
variable {initial s : Cpu}

def nextLoop (base : Address) (s : Cpu) :=
  increment (writeWord s (s.regs.rsp+8) s.regs.rdx (sitePC base 24)) .r13 (sitePC base 15)

def nextTrace (base sp : Address) := [writeEvent base 23 (sp+8),event base 24,event base 25]

theorem next_loop (entry : SaveEntry initial) (c : Cursor initial 23 s)
    (sp : s.regs.rsp = (stack initial).base)
    (valid : canonical (sitePC initial.rip 15) = true) :
    Replay initial.rip (continuation initial) s (nextTrace initial.rip s.regs.rsp) (nextLoop initial.rip s) ∧
      Cursor initial 15 (nextLoop initial.rip s) := by
  let t := writeWord s (s.regs.rsp+8) s.regs.rdx (sitePC initial.rip 24)
  let u := increment t .r13 (sitePC initial.rip 25)
  obtain ⟨a,ct⟩ := c.storeAt (j := 24) entry .rsp .rdx 8 5 rfl rfl (by
    change ImageLoaded _ (s.mem.writeSize .q (s.regs.rsp+8) _)
    rw [sp]
    exact local_image entry c.image _ 8 (by decide))
  change Cursor initial 24 t at ct
  have step1 : step (instructionAt 24) t = u := by
    change step ⟨.un .inc .q (.reg .r13),3⟩ t = _
    rw [step_inc_reg .q .r13 ct.live,ct.pc,site_add _ 24 25 3#64 rfl]
    simp [u,increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  have b := ct.instruction entry step1 (show observe t (instructionAt 24) = event initial.rip 24 from rfl)
  have cu : Cursor initial 25 u := ⟨rfl,c.live,ct.image⟩
  have jump : step (instructionAt 25) u = nextLoop initial.rip s := by
    change step ⟨.jmp (.rel (-45)),2⟩ u = _
    have edge : u.rip + BitVec.ofNat 64 2 + (-45) = sitePC initial.rip 15 := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 25 15 _ rfl]
    rw [step_jmp_rel _ cu.live (by rw [edge]; exact valid),edge]
    rfl
  have d := cu.instruction entry jump (show observe u (instructionAt 25) = event initial.rip 25 from rfl)
  exact ⟨a.append (b.append d),rfl,c.live,ct.image⟩

end Discv5.NodesPack.X86_64
