import Proofs.Discv5RequestsResendX86_64Marker

namespace Discv5.RequestsResend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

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

def selfTarget (slot peer : Address) : Site := if (slot == peer) then 42 else 14
def selfTrace (base : Address) := [event base 12,event base 13]
def selfState (base slot peer : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q slot peer s.flags, rip := sitePC base (selfTarget slot peer)}

theorem self_run {initial s : Cpu} {slot peer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s) (arg : s.regs.rbp = slot) (orig : s.regs.rbx = peer)
    (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s (selfTrace initial.rip) (selfState initial.rip slot peer s) ∧
      Cursor initial (selfTarget slot peer) (selfState initial.rip slot peer s) := by
  let t : Cpu := {s with flags := Flags.sub .q slot peer s.flags, rip := sitePC initial.rip 13}
  have effect : step (instructionAt 12) s = t := by
    change step ⟨.bin .cmp .q (.reg .rbp) (.reg .rbx),3⟩ s = _
    rw [step_cmp_reg_reg .q .rbp .rbx cur.live,cur.pc,site_add _ 12 13 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,orig]
  have obs : observe s (instructionAt 12) = event initial.rip 12 :=
    congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 13 t := ⟨rfl,cur.live,cur.image⟩
  have z : Cc.e.eval t.flags = (slot == peer) := Discv5.IPLAN.X86_64.sub_zf_q _ _ _
  have path := ct.selectAt (yes := 42) (no := 14) entry .e 110 (slot == peer) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def nodeResultTarget (answer : Address) : Site := if (answer == 0#64) then 42 else 22
def nodeResultTrace (base : Address) := [event base 20,event base 21]
def nodeResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (nodeResultTarget answer))

theorem nodeResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s (nodeResultTrace initial.rip) (nodeResultState initial.rip answer s) ∧
      Cursor initial (nodeResultTarget answer) (nodeResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 21) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 42) (no := 22) entry .e 83 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def endpointResultTarget (answer : Address) : Site := if (answer == 0#64) then 42 else 28
def endpointResultTrace (base : Address) := [event base 26,event base 27]
def endpointResultState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (endpointResultTarget answer))

theorem endpointResult_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s (endpointResultTrace initial.rip) (endpointResultState initial.rip answer s) ∧
      Cursor initial (endpointResultTarget answer) (endpointResultState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 27) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 42) (no := 28) entry .e 60 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.RequestsResend.X86_64
