import Proofs.Discv5OnPingX86_64Calls

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def testRdx (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rdx (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRdx s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rdx == 0#64) := by
  have effect : step (instructionAt i) s = testRdx s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rdx .rdx start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRdx, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRdx, Flags.logic, Flags.fromResult, Value.isZero]⟩

def statusTarget (status : Address) : Site := if status = 0#64 then 36 else 15

def selectTrace (base : Address) := [event base 13,event base 14]

def tested (base status : Address) (s : Cpu) := (testRdx s (sitePC base 14)).setRip (sitePC base (statusTarget status))

theorem select_run {initial s : Cpu} {status : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s) (reg : s.regs.rdx = status)
    (valid : canonical (sitePC initial.rip 36) = true) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (tested initial.rip status s) ∧
    Cursor initial (statusTarget status) (tested initial.rip status s) := by
  let t := testRdx s (sitePC initial.rip 14)
  obtain ⟨r,c,z⟩ := cur.testAt (j := 14) entry rfl rfl
  change Cursor initial 14 t at c
  have pick : Cc.e.eval t.flags = (status == 0#64) := by rw [← reg]; exact z
  have step' : step (instructionAt 14) t = tested initial.rip status s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 86) = true := by
      rw [c.pc, BitVec.add_assoc, site_add _ 14 36 _ rfl]
      exact valid
    change step ⟨.jcc .e 86,2⟩ t = t.setRip (sitePC initial.rip (statusTarget status))
    rw [step_jcc .e 86 c.live ok,pick,statusTarget]
    by_cases h : status = 0#64
    · rw [if_pos (by simp [h]),if_pos h,c.pc,BitVec.add_assoc,site_add _ 14 36 _ rfl]
      rfl
    · rw [if_neg (by simp [h]),if_neg h,c.pc,site_add _ 14 15 _ rfl]
      rfl
  have jump := c.instruction entry step' (show observe t (instructionAt 14) = event initial.rip 14 from rfl)
  exact ⟨r.append jump,rfl,cur.live,cur.image⟩

end Discv5.OnPing.X86_64
