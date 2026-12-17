import Proofs.Discv5RequestEndX86_64Octet

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


theorem Cursor.jumpAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (width : Nat) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), width⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 width + disp) = BitVec.ofNat 64 offsets[j.val]!)
    (valid : canonical (sitePC initial.rip j) = true) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have eq : s.rip + BitVec.ofNat 64 width + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op,step_jmp_rel disp start.live (by rw [eq]; exact valid),eq]
    rfl
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,width,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

theorem success_exit {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s [event initial.rip 25] (s.setRip (sitePC initial.rip 60)) ∧
      Cursor initial 60 (s.setRip (sitePC initial.rip 60)) :=
  cur.jumpAt (j := 60) entry 5 131 rfl rfl valid

theorem removal_exit {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s [event initial.rip 38] (s.setRip (sitePC initial.rip 60)) ∧
      Cursor initial 60 (s.setRip (sitePC initial.rip 60)) :=
  cur.jumpAt (j := 60) entry 2 84 rfl rfl valid

def testRbp (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rbp (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testStatus {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRbp s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rbp == 0#64) := by
  have effect : step (instructionAt i) s = testRbp s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rbp .rbp start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRbp, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRbp, Flags.logic, Flags.fromResult, Value.isZero]⟩

def statusTarget (answer : Address) : Site := if (answer == 0#64) then 26 else 23
def statusTrace (base : Address) := [event base 21,event base 22]
def statusState (base answer : Address) (s : Cpu) :=
  testRbp s (sitePC base (statusTarget answer))

theorem status_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (arg : s.regs.rbp = answer)
    (valid : canonical (sitePC initial.rip 26) = true) :
    Replay initial.rip (continuation initial) s (statusTrace initial.rip) (statusState initial.rip answer s) ∧
      Cursor initial (statusTarget answer) (statusState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testStatus (j := 22) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 26) (no := 23) entry 2 .e 15 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.RequestEnd.X86_64
