import Proofs.Discv5RequestEndX86_64Word

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem Cursor.selectAt {initial s : Cpu} {i yes no : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (width : Nat) (cc : Cc) (disp : Address) (take : Bool)
    (op : instructionAt i = ⟨.jcc cc disp, width⟩) (test : cc.eval s.flags = take)
    (dst : BitVec.ofNat 64 offsets[i.val]! + (BitVec.ofNat 64 width + disp) = BitVec.ofNat 64 offsets[yes.val]!)
    (fall : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 width = BitVec.ofNat 64 offsets[no.val]!)
    (valid : canonical (sitePC initial.rip yes) = true) :
    let t := s.setRip (sitePC initial.rip (if take then yes else no))
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial (if take then yes else no) t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · have allowed (_ : cc.eval s.flags = true) : canonical (s.rip + BitVec.ofNat 64 width + disp) = true := by
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      exact valid
    rw [op,step_jcc cc disp cur.live allowed,test]
    cases take
    · change s.setRip (s.rip + BitVec.ofNat 64 width) = _
      rw [cur.pc,site_add _ i no _ fall]
      rfl
    · change s.setRip (s.rip + BitVec.ofNat 64 width + disp) = _
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      rfl
  · unfold event
    rw [op]
    exact congrArg (fun pc => (⟨pc,width,none,none⟩ : Access)) cur.pc

def testRax (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rax (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRax s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rax == 0#64) := by
  have effect : step (instructionAt i) s = testRax s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rax .rax start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRax, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRax, Flags.logic, Flags.fromResult, Value.isZero]⟩

def node_findResultTarget (answer : Address) : Site := if (answer == 0#64) then 60 else 19
def node_findResultTrace (base : Address) := [event base 17,event base 18]
def node_findResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (node_findResultTarget answer))

theorem node_findResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (node_findResultTrace initial.rip) (node_findResultState initial.rip answer s) ∧
      Cursor initial (node_findResultTarget answer) (node_findResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 18) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 60) (no := 19) entry 6 .e 159 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def candidate_findResultTarget (answer : Address) : Site := if (answer == 0#64) then 57 else 52
def candidate_findResultTrace (base : Address) := [event base 50,event base 51]
def candidate_findResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (candidate_findResultTarget answer))

theorem candidate_findResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 57) = true) :
    Replay initial.rip (continuation initial) s (candidate_findResultTrace initial.rip) (candidate_findResultState initial.rip answer s) ∧
      Cursor initial (candidate_findResultTarget answer) (candidate_findResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 51) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 57) (no := 52) entry 2 .e 21 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.RequestEnd.X86_64
