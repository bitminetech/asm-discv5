import Proofs.Discv5OnFindNodeX86_64Arithmetic
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

def beginSelectTrace (base : Address) : List Access := [event base 47,
  event base 48]

def beginSelectState (base : Address) (s : Cpu) :=
  let t48 := zeroRegister s .r13 (sitePC base 48)
  let t49 := zeroRegister t48 .r14 (sitePC base 49)
  t49

theorem beginSelect_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s) :
    Replay initial.rip (continuation initial) s (beginSelectTrace initial.rip) (beginSelectState initial.rip s) ∧
      Cursor initial 49 (beginSelectState initial.rip s) := by
  let t48 := zeroRegister s .r13 (sitePC initial.rip 48)
  obtain ⟨r47,c48⟩ := cur.zeroAt (j := 48) entry .r13 3 rfl rfl
  obtain ⟨r48,c49⟩ := c48.zeroAt (j := 49) entry .r14 3 rfl rfl
  exact ⟨r47.append (r48),c49⟩

def nextDistanceTrace (base addr : Address) : List Access := [readEvent base 53 addr 8]

def nextDistanceState (base word : Address) (s : Cpu) :=
  let t54 := movePC s .rax word (sitePC base 54)
  t54

theorem nextDistance_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s)
    (location : s.regs.r15 + 13280#64 + (s.regs.r14 <<< 3) = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (nextDistanceTrace initial.rip addr) (nextDistanceState initial.rip word s) ∧
      Cursor initial 54 (nextDistanceState initial.rip word s) := by
  have found : s.regs.get .r15 + (13280 : Address) + (s.regs.get .r14 <<< 3) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadIndex (j := 54) entry .rax .r15 .r14 13280 8 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r53,c54⟩ := path
  exact ⟨r53,c54⟩

def stashDistanceTrace (base addr : Address) : List Access := [writeEvent base 54 addr,
  event base 55]

def stashDistanceState (base addr word : Address) (s : Cpu) :=
  let t55 := putWord s (sitePC base 55) addr word
  let t56 := increment t55 .r14 (sitePC base 56)
  t56

theorem stashDistance_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 54 s)
    (location : s.regs.rsp + 0#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (stashDistanceTrace initial.rip addr) (stashDistanceState initial.rip addr word s) ∧
      Cursor initial 56 (stashDistanceState initial.rip addr word s) := by
  let t55 := putWord s (sitePC initial.rip 55) addr word
  obtain ⟨r54,c55⟩ := cur.store (j := 55) entry .rsp 0 addr word 4 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  obtain ⟨r55,c56⟩ := c55.incAt (j := 56) entry .r14 3 rfl rfl
  exact ⟨r54.append (r55),c56⟩

def putSelfTrace (base addr : Address) : List Access := [writeEvent base 58 addr]

def putSelfState (base addr word : Address) (s : Cpu) :=
  let t59 := putWord s (sitePC base 59) addr word
  t59

theorem putSelf_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 58 s)
    (location : s.regs.r15 + 13408#64 + (s.regs.r13 <<< 3) = addr)
    (value : 0#64 = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (putSelfTrace initial.rip addr) (putSelfState initial.rip addr word s) ∧
      Cursor initial 59 (putSelfState initial.rip addr word s) := by
  obtain ⟨r58,c59⟩ := cur.storeIndex (j := 59) entry .r15 .r13 13408 addr word 12 location (Or.inl (by rw [← value]; rfl)) rfl sep
  exact ⟨r58,c59⟩

def addedSelfTrace (base : Address) : List Access := [event base 59,
  event base 60]

def addedSelfState (base : Address) (s : Cpu) :=
  let t60 := increment s .r13 (sitePC base 60)
  let t61 := t60.setRip (sitePC base 49)
  t61

theorem addedSelf_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 59 s)
    (valid : canonical (sitePC initial.rip 49) = true) :
    Replay initial.rip (continuation initial) s (addedSelfTrace initial.rip) (addedSelfState initial.rip s) ∧
      Cursor initial 49 (addedSelfState initial.rip s) := by
  let t60 := increment s .r13 (sitePC initial.rip 60)
  obtain ⟨r59,c60⟩ := cur.incAt (j := 60) entry .r13 3 rfl rfl
  obtain ⟨r60,c61⟩ := c60.jumpAt (j := 49) entry 2 (-48) rfl rfl valid
  exact ⟨r59.append (r60),c61⟩

end Discv5.OnFindNode.X86_64
