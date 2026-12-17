import Proofs.Discv5OnNodesX86_64Word

namespace Discv5.OnNodes.X86_64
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

def testRdx (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rdx (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testHigh {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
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

def item_uintResultTarget (answer : Address) : Site := if (answer == 0#64) then 95 else 17
def item_uintResultTrace (base : Address) := [event base 15,event base 16]
def item_uintResultState (base answer : Address) (s : Cpu) :=
  testRdx s (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s) (arg : s.regs.rdx = answer)
    (valid : canonical (sitePC initial.rip 95) = true) :
    Replay initial.rip (continuation initial) s (item_uintResultTrace initial.rip) (item_uintResultState initial.rip answer s) ∧
      Cursor initial (item_uintResultTarget answer) (item_uintResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testHigh (j := 16) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 95) (no := 17) entry 6 .e 315 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def msg_field_2ResultTarget (answer : Address) : Site := if (answer == 0#64) then 95 else 23
def msg_field_2ResultTrace (base : Address) := [event base 21,event base 22]
def msg_field_2ResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (msg_field_2ResultTarget answer))

theorem msg_field_2Result_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 95) = true) :
    Replay initial.rip (continuation initial) s (msg_field_2ResultTrace initial.rip) (msg_field_2ResultState initial.rip answer s) ∧
      Cursor initial (msg_field_2ResultTarget answer) (msg_field_2ResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 22) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 95) (no := 23) entry 6 .e 289 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def request_matchResultTarget (answer : Address) : Site := if (answer == 0#64) then 95 else 36
def request_matchResultTrace (base : Address) := [event base 34,event base 35]
def request_matchResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (request_matchResultTarget answer))

theorem request_matchResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 95) = true) :
    Replay initial.rip (continuation initial) s (request_matchResultTrace initial.rip) (request_matchResultState initial.rip answer s) ∧
      Cursor initial (request_matchResultTarget answer) (request_matchResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 35) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 95) (no := 36) entry 6 .e 228 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnNodes.X86_64
