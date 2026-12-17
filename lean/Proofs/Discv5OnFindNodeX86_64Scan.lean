import Proofs.Discv5OnFindNodeX86_64Arithmetic
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

def beginMembersTrace (base addr : Address) : List Access := [readEvent base 61 addr 8,
  event base 62,
  event base 63]

def beginMembersState (base word : Address) (s : Cpu) :=
  let t62 := movePC s .rbx word (sitePC base 62)
  let t63 := addRegister t62 .rbx 2096 (sitePC base 63)
  let t64 := movePC t63 .rbp 442 (sitePC base 64)
  t64

theorem beginMembers_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 61 s)
    (location : s.regs.r15 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (beginMembersTrace initial.rip addr) (beginMembersState initial.rip word s) ∧
      Cursor initial 64 (beginMembersState initial.rip word s) := by
  let t62 := movePC s .rbx word (sitePC initial.rip 62)
  let t63 := addRegister t62 .rbx 2096 (sitePC initial.rip 63)
  have found : s.regs.get .r15 + (8 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 62) entry .rbx .r15 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r61,c62⟩ := path
  obtain ⟨r62,c63⟩ := c62.addAt (j := 63) entry .rbx 2096 7 rfl rfl
  obtain ⟨r63,c64⟩ := c63.immAt (j := 64) entry .rbp 442 5 rfl rfl
  exact ⟨r61.append (r62.append (r63)),c64⟩

def localIdentityTrace (base addr : Address) : List Access := [readEvent base 70 addr 8,
  event base 71]

def localIdentityState (base word : Address) (s : Cpu) :=
  let t71 := movePC s .rdi word (sitePC base 71)
  let t72 := addRegister t71 .rdi 72 (sitePC base 72)
  t72

theorem localIdentity_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 70 s)
    (location : s.regs.r15 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (localIdentityTrace initial.rip addr) (localIdentityState initial.rip word s) ∧
      Cursor initial 72 (localIdentityState initial.rip word s) := by
  let t71 := movePC s .rdi word (sitePC initial.rip 71)
  have found : s.regs.get .r15 + (8 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 71) entry .rdi .r15 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r70,c71⟩ := path
  obtain ⟨r71,c72⟩ := c71.addAt (j := 72) entry .rdi 72 4 rfl rfl
  exact ⟨r70.append (r71),c72⟩

def putMemberTrace (base addr : Address) : List Access := [writeEvent base 76 addr]

def putMemberState (base addr word : Address) (s : Cpu) :=
  let t77 := putWord s (sitePC base 77) addr word
  t77

theorem putMember_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 76 s)
    (location : s.regs.r15 + 13408#64 + (s.regs.r13 <<< 3) = addr)
    (value : s.regs.rbx = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (putMemberTrace initial.rip addr) (putMemberState initial.rip addr word s) ∧
      Cursor initial 77 (putMemberState initial.rip addr word s) := by
  obtain ⟨r76,c77⟩ := cur.storeIndex (j := 77) entry .r15 .r13 13408 addr word 8 location (Or.inr ⟨.rbx,rfl,value⟩) rfl sep
  exact ⟨r76,c77⟩

def addedMemberTrace (base : Address) : List Access := [event base 77]

def addedMemberState (base : Address) (s : Cpu) :=
  let t78 := increment s .r13 (sitePC base 78)
  t78

theorem addedMember_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 77 s) :
    Replay initial.rip (continuation initial) s (addedMemberTrace initial.rip) (addedMemberState initial.rip s) ∧
      Cursor initial 78 (addedMemberState initial.rip s) := by
  obtain ⟨r77,c78⟩ := cur.incAt (j := 78) entry .r13 3 rfl rfl
  exact ⟨r77,c78⟩

def endMembersTrace (base : Address) : List Access := [event base 81]

def endMembersState (base : Address) (s : Cpu) :=
  let t82 := s.setRip (sitePC base 49)
  t82

theorem endMembers_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 81 s)
    (valid : canonical (sitePC initial.rip 49) = true) :
    Replay initial.rip (continuation initial) s (endMembersTrace initial.rip) (endMembersState initial.rip s) ∧
      Cursor initial 49 (endMembersState initial.rip s) := by
  obtain ⟨r81,c82⟩ := cur.jumpAt (j := 49) entry 5 (-132) rfl rfl valid
  exact ⟨r81,c82⟩

end Discv5.OnFindNode.X86_64
