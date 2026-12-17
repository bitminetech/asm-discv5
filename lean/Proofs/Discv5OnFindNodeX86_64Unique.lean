import Proofs.Discv5OnFindNodeX86_64Arithmetic
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

def beginUniqueTrace (base : Address) : List Access := [event base 37]

def beginUniqueState (base : Address) (s : Cpu) :=
  let t38 := zeroRegister s .rcx (sitePC base 38)
  t38

theorem beginUnique_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) :
    Replay initial.rip (continuation initial) s (beginUniqueTrace initial.rip) (beginUniqueState initial.rip s) ∧
      Cursor initial 38 (beginUniqueState initial.rip s) := by
  obtain ⟨r37,c38⟩ := cur.zeroAt (j := 38) entry .rcx 2 rfl rfl
  exact ⟨r37,c38⟩

def skipPriorTrace (base : Address) : List Access := [event base 42,
  event base 43]

def skipPriorState (base : Address) (s : Cpu) :=
  let t43 := increment s .rcx (sitePC base 43)
  let t44 := t43.setRip (sitePC base 38)
  t44

theorem skipPrior_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s)
    (valid : canonical (sitePC initial.rip 38) = true) :
    Replay initial.rip (continuation initial) s (skipPriorTrace initial.rip) (skipPriorState initial.rip s) ∧
      Cursor initial 38 (skipPriorState initial.rip s) := by
  let t43 := increment s .rcx (sitePC initial.rip 43)
  obtain ⟨r42,c43⟩ := cur.incAt (j := 43) entry .rcx 3 rfl rfl
  obtain ⟨r43,c44⟩ := c43.jumpAt (j := 38) entry 2 (-20) rfl rfl valid
  exact ⟨r42.append (r43),c44⟩

def putDistanceTrace (base addr : Address) : List Access := [writeEvent base 44 addr]

def putDistanceState (base addr word : Address) (s : Cpu) :=
  let t45 := putWord s (sitePC base 45) addr word
  t45

theorem putDistance_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s)
    (location : s.regs.r15 + 13280#64 + (s.regs.r12 <<< 3) = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (putDistanceTrace initial.rip addr) (putDistanceState initial.rip addr word s) ∧
      Cursor initial 45 (putDistanceState initial.rip addr word s) := by
  obtain ⟨r44,c45⟩ := cur.storeIndex (j := 45) entry .r15 .r12 13280 addr word 8 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r44,c45⟩

def addedDistanceTrace (base : Address) : List Access := [event base 45,
  event base 46]

def addedDistanceState (base : Address) (s : Cpu) :=
  let t46 := increment s .r12 (sitePC base 46)
  let t47 := t46.setRip (sitePC base 23)
  t47

theorem addedDistance_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 45 s)
    (valid : canonical (sitePC initial.rip 23) = true) :
    Replay initial.rip (continuation initial) s (addedDistanceTrace initial.rip) (addedDistanceState initial.rip s) ∧
      Cursor initial 23 (addedDistanceState initial.rip s) := by
  let t46 := increment s .r12 (sitePC initial.rip 46)
  obtain ⟨r45,c46⟩ := cur.incAt (j := 46) entry .r12 3 rfl rfl
  obtain ⟨r46,c47⟩ := c46.jumpAt (j := 23) entry 2 (-85) rfl rfl valid
  exact ⟨r45.append (r46),c47⟩

end Discv5.OnFindNode.X86_64
