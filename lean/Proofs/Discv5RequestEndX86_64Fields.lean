import Proofs.Discv5RequestEndX86_64Choice

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def freeTrace (base q : Address) : List Access := [⟨sitePC base 10,4,none,some ((q+124#64),1)⟩]

def freeState (base q : Address) (s : Cpu) :=
  putOctet s (sitePC base 11) (q+124#64) 0

theorem free_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) (arg : s.regs.rbx = q)
    (sep : ¬(callerCode initial).Contains (q+124#64)) :
    Replay initial.rip (continuation initial) s (freeTrace initial.rip q) (freeState initial.rip q s) ∧
      Cursor initial 11 (freeState initial.rip q s) := by
  refine cur.store8 (j := 11) entry .rbx 124 (q+124#64) 0 4
    (congrArg (fun a => a+124#64) arg) (.inl rfl) rfl ?_
  intro r hr
  have : r = 0 := by omega
  subst r
  simpa using sep

def finishCheckTrace (base q : Address) : List Access := [⟨sitePC base 20,5,none,some ((q+108#64),1)⟩]

def finishCheckState (base q : Address) (s : Cpu) :=
  putOctet s (sitePC base 21) (q+108#64) 0

theorem finishCheck_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) (arg : s.regs.r13 = q)
    (sep : ¬(callerCode initial).Contains (q+108#64)) :
    Replay initial.rip (continuation initial) s (finishCheckTrace initial.rip q) (finishCheckState initial.rip q s) ∧
      Cursor initial 21 (finishCheckState initial.rip q s) := by
  refine cur.store8 (j := 21) entry .r13 108 (q+108#64) 0 5
    (congrArg (fun a => a+108#64) arg) (.inl rfl) rfl ?_
  intro r hr
  have : r = 0 := by omega
  subst r
  simpa using sep

def setLiveTrace (base q : Address) : List Access := [⟨sitePC base 23,5,none,some ((q+106#64),1)⟩]

def setLiveState (base q : Address) (s : Cpu) :=
  putOctet s (sitePC base 24) (q+106#64) 1

theorem setLive_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) (arg : s.regs.r13 = q)
    (sep : ¬(callerCode initial).Contains (q+106#64)) :
    Replay initial.rip (continuation initial) s (setLiveTrace initial.rip q) (setLiveState initial.rip q s) ∧
      Cursor initial 24 (setLiveState initial.rip q s) := by
  refine cur.store8 (j := 24) entry .r13 106 (q+106#64) 1 5
    (congrArg (fun a => a+106#64) arg) (.inl rfl) rfl ?_
  intro r hr
  have : r = 0 := by omega
  subst r
  simpa using sep

def resetCountTrace (base q : Address) : List Access := [⟨sitePC base 24,5,none,some ((q+107#64),1)⟩]

def resetCountState (base q : Address) (s : Cpu) :=
  putOctet s (sitePC base 25) (q+107#64) 0

theorem resetCount_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) (arg : s.regs.r13 = q)
    (sep : ¬(callerCode initial).Contains (q+107#64)) :
    Replay initial.rip (continuation initial) s (resetCountTrace initial.rip q) (resetCountState initial.rip q s) ∧
      Cursor initial 25 (resetCountState initial.rip q s) := by
  refine cur.store8 (j := 25) entry .r13 107 (q+107#64) 0 5
    (congrArg (fun a => a+107#64) arg) (.inl rfl) rfl ?_
  intro r hr
  have : r = 0 := by omega
  subst r
  simpa using sep

def setCountTrace (base q : Address) : List Access := [⟨sitePC base 28,4,none,some ((q+107#64),1)⟩]

def setCountState (base q v : Address) (s : Cpu) :=
  putOctet s (sitePC base 29) (q+107#64) v

theorem setCount_run {initial s : Cpu} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) (arg : s.regs.r13 = q)
    (input : s.regs.rax = v)
    (sep : ¬(callerCode initial).Contains (q+107#64)) :
    Replay initial.rip (continuation initial) s (setCountTrace initial.rip q) (setCountState initial.rip q v s) ∧
      Cursor initial 29 (setCountState initial.rip q v s) := by
  refine cur.store8 (j := 29) entry .r13 107 (q+107#64) v 4
    (congrArg (fun a => a+107#64) arg) (.inr ⟨.rax,rfl,input⟩) rfl ?_
  intro r hr
  have : r = 0 := by omega
  subst r
  simpa using sep

end Discv5.RequestEnd.X86_64
