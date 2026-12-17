import Proofs.Discv5NodesPackX86_64More

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (testRegister)

theorem Cursor.testRegisterAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (reg : GPR) (op : instructionAt i = ⟨.bin .test .q (.reg reg) (.reg reg), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRegister s reg (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = ((s.regs.get reg) == 0#64) := by
  have effect : step (instructionAt i) s = testRegister s reg (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q reg reg start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRegister, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRegister, Flags.logic, Flags.fromResult, Value.isZero]⟩

def dispatchTarget (send : Address) : Site := if send = 0#64 then 35 else 29
def dispatchTrace (base : Address) := [event base 27,event base 28]
def dispatch (base send : Address) (s : Cpu) :=
  (testRegister s .rbp (sitePC base 28)).setRip (sitePC base (dispatchTarget send))

theorem dispatch_run {initial s : Cpu} {send : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (mode : s.regs.rbp = send)
    (valid : canonical (sitePC initial.rip 35) = true) :
    Replay initial.rip (continuation initial) s (dispatchTrace initial.rip) (dispatch initial.rip send s) ∧
    Cursor initial (dispatchTarget send) (dispatch initial.rip send s) := by
  let t := testRegister s .rbp (sitePC initial.rip 28)
  obtain ⟨r,c,eq⟩ := cur.testRegisterAt (j := 28) entry .rbp rfl rfl
  change t.flags.zf = (s.regs.rbp == 0) at eq
  rw [mode] at eq
  have pick : Cc.e.eval t.flags = (send == 0) := eq
  have effect : step (instructionAt 28) t = dispatch initial.rip send s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 23) = true := by
      rw [show t.rip = sitePC initial.rip 28 from rfl,BitVec.add_assoc,site_add _ 28 35 _ rfl]
      exact valid
    change step ⟨.jcc .e 23,2⟩ t = t.setRip (sitePC initial.rip (dispatchTarget send))
    rw [step_jcc .e 23 c.live ok,pick,dispatchTarget,show t.rip = sitePC initial.rip 28 from rfl]
    by_cases h : send = 0#64
    · rw [if_pos (by simp [h]),if_pos h,BitVec.add_assoc,site_add _ 28 35 _ rfl]
      rfl
    · rw [if_neg (by simp [h]),if_neg h,site_add _ 28 29 _ rfl]
      rfl
  have jump := c.instruction entry effect (show observe t (instructionAt 28) = event initial.rip 28 from rfl)
  exact ⟨r.append jump,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.X86_64
