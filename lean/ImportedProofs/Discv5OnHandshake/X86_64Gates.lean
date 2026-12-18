import ImportedProofs.Discv5OnHandshake.X86_64Cells

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def testR14 (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.r14 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testSource {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testR14 s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.r14 == 0#64) := by
  have effect : step (instructionAt i) s = testR14 s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .r14 .r14 start.live, start.pc, site_add _ i j 3#64 next]
    simp [testR14, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testR14, Flags.logic, Flags.fromResult, Value.isZero]⟩

def missJump (v : Address) := (v == 0#64)
def missTarget (v : Address) : Site := if missJump v then 90 else 16
def missTrace (base : Address) := [event base 14, event base 15]

def missState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (missTarget v))

theorem miss_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (missTrace initial.rip)
      (missState initial.rip v s) ∧ Cursor initial (missTarget v) (missState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 15) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testRax s (sitePC initial.rip 15)).flags = missJump v := hz
  have path := ct.selectAt (yes := 90) (no := 16) entry 6 .e 367 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : Site := if decodeFailedJump v then 90 else 27
def decodeFailedTrace (base : Address) := [event base 25, event base 26]

def decodeFailedState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (decodeFailedTrace initial.rip)
      (decodeFailedState initial.rip v s) ∧ Cursor initial (decodeFailedTarget v) (decodeFailedState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 26) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 26)).flags = decodeFailedJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 90) (no := 27) entry 6 .ne 309 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def idMismatchJump (v : Address) := (v == 0#64)
def idMismatchTarget (v : Address) : Site := if idMismatchJump v then 90 else 33
def idMismatchTrace (base : Address) := [event base 31, event base 32]

def idMismatchState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (idMismatchTarget v))

theorem idMismatch_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (idMismatchTrace initial.rip)
      (idMismatchState initial.rip v s) ∧ Cursor initial (idMismatchTarget v) (idMismatchState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 32) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testRax s (sitePC initial.rip 32)).flags = idMismatchJump v := hz
  have path := ct.selectAt (yes := 90) (no := 33) entry 6 .e 280 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def noPeerJump (v : Address) := (v == 0#64)
def noPeerTarget (v : Address) : Site := if noPeerJump v then 90 else 41
def noPeerTrace (base : Address) := [event base 39, event base 40]

def noPeerState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (noPeerTarget v))

theorem noPeer_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (noPeerTrace initial.rip)
      (noPeerState initial.rip v s) ∧ Cursor initial (noPeerTarget v) (noPeerState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 40) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testRax s (sitePC initial.rip 40)).flags = noPeerJump v := hz
  have path := ct.selectAt (yes := 90) (no := 41) entry 6 .e 245 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def badIdentityJump (v : Address) := !(v == 0#64)
def badIdentityTarget (v : Address) : Site := if badIdentityJump v then 90 else 50
def badIdentityTrace (base : Address) := [event base 48, event base 49]

def badIdentityState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (badIdentityTarget v))

theorem badIdentity_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (badIdentityTrace initial.rip)
      (badIdentityState initial.rip v s) ∧ Cursor initial (badIdentityTarget v) (badIdentityState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 49) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 49)).flags = badIdentityJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 90) (no := 50) entry 6 .ne 201 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def badKeyJump (v : Address) := !(v == 0#64)
def badKeyTarget (v : Address) : Site := if badKeyJump v then 90 else 68
def badKeyTrace (base : Address) := [event base 66, event base 67]

def badKeyState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (badKeyTarget v))

theorem badKey_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 66 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (badKeyTrace initial.rip)
      (badKeyState initial.rip v s) ∧ Cursor initial (badKeyTarget v) (badKeyState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 67) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 67)).flags = badKeyJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 90) (no := 68) entry 2 .ne 110 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : Site := if badTagJump v then 90 else 75
def badTagTrace (base : Address) := [event base 73, event base 74]

def badTagState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (badTagTarget v))

theorem badTag_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 73 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (badTagTrace initial.rip)
      (badTagState initial.rip v s) ∧ Cursor initial (badTagTarget v) (badTagState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 74) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 74)).flags = badTagJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 90) (no := 75) entry 2 .ne 72 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def cachedJump (v : Address) := (v == 0#64)
def cachedTarget (v : Address) : Site := if cachedJump v then 88 else 84
def cachedTrace (base : Address) := [event base 82, event base 83]

def cachedState (base : Address) (v : Address) (s : Cpu) :=
  testR14 s (sitePC base (cachedTarget v))

theorem cached_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 82 s) (arg : s.regs.r14 = v)
    (valid : canonical (sitePC initial.rip 88) = true) :
    Replay initial.rip (continuation initial) s (cachedTrace initial.rip)
      (cachedState initial.rip v s) ∧ Cursor initial (cachedTarget v) (cachedState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testSource (j := 83) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testR14 s (sitePC initial.rip 83)).flags = cachedJump v := hz
  have path := ct.selectAt (yes := 88) (no := 84) entry 2 .e 22 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnHandshake.X86_64
