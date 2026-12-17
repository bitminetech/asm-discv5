import Proofs.Discv5LookupAdvanceX86_64Control

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.ChallengeFind.X86_64 (increment zeroRegister)

def tallyTrace (base : Address) := [event base 27]

def tally (base : Address) (s : Cpu) :=
  let t := increment s .rbp (sitePC base 28)
  t

theorem tally_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 27 s) :
    Replay initial.rip (continuation initial) s (tallyTrace initial.rip) (tally initial.rip s) ∧
      Cursor initial 28 (tally initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 28) entry .rbp rfl rfl
  exact ⟨a,ct⟩

def countStepTrace (base : Address) := [event base 28,event base 29]

def countStep (base : Address) (s : Cpu) :=
  let t := increment s .r12 (sitePC base 29)
  t.setRip (sitePC base 21)

theorem countStep_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 28 s)
    (valid : canonical (sitePC initial.rip 21) = true) :
    Replay initial.rip (continuation initial) s (countStepTrace initial.rip) (countStep initial.rip s) ∧
      Cursor initial 21 (countStep initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 29) entry .r12 rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 21) entry (-30) rfl rfl valid
  exact ⟨a.append b,cu⟩

def resetPassTrace (base : Address) := [event base 30,event base 31]

def resetPass (base : Address) (s : Cpu) :=
  let t := zeroRegister s .r12 (sitePC base 31)
  zeroRegister t .r14 (sitePC base 32)

theorem resetPass_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 30 s) :
    Replay initial.rip (continuation initial) s (resetPassTrace initial.rip) (resetPass initial.rip s) ∧
      Cursor initial 32 (resetPass initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.zeroAt (j := 31) entry .r12 3 rfl rfl
  obtain ⟨b,cu⟩ := ct.zeroAt (j := 32) entry .r14 3 rfl rfl
  exact ⟨a.append b,cu⟩

def askStepTrace (base : Address) := [event base 57,event base 58]

def askStep (base : Address) (s : Cpu) :=
  let t := increment s .r12 (sitePC base 58)
  t.setRip (sitePC base 32)

theorem askStep_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 57 s)
    (valid : canonical (sitePC initial.rip 32) = true) :
    Replay initial.rip (continuation initial) s (askStepTrace initial.rip) (askStep initial.rip s) ∧
      Cursor initial 32 (askStep initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 58) entry .r12 rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 32) entry (-97) rfl rfl valid
  exact ⟨a.append b,cu⟩

def launchedTrace (base : Address) := [event base 54,event base 55]

def launched (base : Address) (s : Cpu) :=
  let t := increment s .rbp (sitePC base 55)
  t.setRip (sitePC base 57)

theorem launched_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 54 s)
    (valid : canonical (sitePC initial.rip 57) = true) :
    Replay initial.rip (continuation initial) s (launchedTrace initial.rip) (launched initial.rip s) ∧
      Cursor initial 57 (launched initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 55) entry .rbp rfl rfl
  obtain ⟨b,cu⟩ := ct.jumpAt (j := 57) entry (3) rfl rfl valid
  exact ⟨a.append b,cu⟩

def delayedTrace (base : Address) := [event base 56]

def delayed (base : Address) (s : Cpu) :=
  let t := increment s .r14 (sitePC base 57)
  t

theorem delayed_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 56 s) :
    Replay initial.rip (continuation initial) s (delayedTrace initial.rip) (delayed initial.rip s) ∧
      Cursor initial 57 (delayed initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.bump (j := 57) entry .r14 rfl rfl
  exact ⟨a,ct⟩

end Discv5.LookupAdvance.X86_64
