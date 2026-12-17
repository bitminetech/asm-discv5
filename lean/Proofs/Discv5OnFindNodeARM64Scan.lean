import Proofs.Discv5OnFindNodeARM64Arithmetic
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginMembersTrace (base addr : Address) : List Access := [⟨sitePC base 67,some (addr,8),none⟩,
  mark base 68,
  mark base 69]

def beginMembersState (base word : Address) (s : State) :=
  let t68 := update s 9 word (sitePC base 68)
  let t69 := update t68 25 (t68.readReg64 (.gpr 9) + 2096) (sitePC base 69)
  let t70 := update t69 26 (442) (sitePC base 70)
  t70

theorem beginMembers_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s)
    (location : s.readReg64 (.gpr 28) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (beginMembersTrace initial.pc addr) (beginMembersState initial.pc word s) ∧
      Cursor initial 70 (beginMembersState initial.pc word s) := by
  let t68 := update s 9 word (sitePC initial.pc 68)
  let t69 := update t68 25 (t68.readReg64 (.gpr 9) + 2096) (sitePC initial.pc 69)
  obtain ⟨r67,c68⟩ := cur.load (j := 68) entry 9 28 8 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r68,c69⟩ := c68.reg (j := 69) entry 25 (t68.readReg64 (.gpr 9) + 2096)
    (add_imm initial.pc t68 (.gpr 25) (.gpr 9) 2096) rfl rfl
  obtain ⟨r69,c70⟩ := c69.reg (j := 70) entry 26 (442)
    (rfl) rfl rfl
  exact ⟨r67.append (r68.append (r69)),c70⟩

def localIdentityTrace (base addr : Address) : List Access := [⟨sitePC base 77,some (addr,8),none⟩,
  mark base 78]

def localIdentityState (base word : Address) (s : State) :=
  let t78 := update s 9 word (sitePC base 78)
  let t79 := update t78 0 (t78.readReg64 (.gpr 9) + 72) (sitePC base 79)
  t79

theorem localIdentity_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 77 s)
    (location : s.readReg64 (.gpr 28) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (localIdentityTrace initial.pc addr) (localIdentityState initial.pc word s) ∧
      Cursor initial 79 (localIdentityState initial.pc word s) := by
  let t78 := update s 9 word (sitePC initial.pc 78)
  obtain ⟨r77,c78⟩ := cur.load (j := 78) entry 9 28 8 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r78,c79⟩ := c78.reg (j := 79) entry 0 (t78.readReg64 (.gpr 9) + 72)
    (add_imm initial.pc t78 (.gpr 0) (.gpr 9) 72) rfl rfl
  exact ⟨r77.append (r78),c79⟩

def memberAddressTrace (base : Address) : List Access := [mark base 83,
  mark base 84]

def memberAddressState (base : Address) (s : State) :=
  let t84 := update s 9 (13408) (sitePC base 84)
  let t85 := update t84 9 (t84.readReg64 (.gpr 28) + t84.readReg64 (.gpr 9)) (sitePC base 85)
  t85

theorem memberAddress_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 83 s) :
    Replay initial.pc (continuation initial) s (memberAddressTrace initial.pc) (memberAddressState initial.pc s) ∧
      Cursor initial 85 (memberAddressState initial.pc s) := by
  let t84 := update s 9 (13408) (sitePC initial.pc 84)
  obtain ⟨r83,c84⟩ := cur.reg (j := 84) entry 9 (13408)
    (rfl) rfl rfl
  obtain ⟨r84,c85⟩ := c84.reg (j := 85) entry 9 (t84.readReg64 (.gpr 28) + t84.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t84 (.gpr 9) (.gpr 28) (.gpr 9)) rfl rfl
  exact ⟨r83.append (r84),c85⟩

def putMemberTrace (base addr : Address) : List Access := [⟨sitePC base 85,none,some (addr,8)⟩]

def putMemberState (base addr word : Address) (s : State) :=
  let t86 := putWord s (sitePC base 86) addr word
  t86

theorem putMember_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 85 s)
    (location : s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 23) <<< 3) = addr)
    (value : s.readReg64 (.gpr 25) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (putMemberTrace initial.pc addr) (putMemberState initial.pc addr word s) ∧
      Cursor initial 86 (putMemberState initial.pc addr word s) := by
  obtain ⟨r85,c86⟩ := cur.storeIndex (j := 86) entry (.gpr 25) 9 23 addr word location value rfl rfl grant sep
  exact ⟨r85,c86⟩

def addedMemberTrace (base : Address) : List Access := [mark base 86]

def addedMemberState (base : Address) (s : State) :=
  let t87 := update s 23 (s.readReg64 (.gpr 23) + 1) (sitePC base 87)
  t87

theorem addedMember_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 86 s) :
    Replay initial.pc (continuation initial) s (addedMemberTrace initial.pc) (addedMemberState initial.pc s) ∧
      Cursor initial 87 (addedMemberState initial.pc s) := by
  obtain ⟨r86,c87⟩ := cur.reg (j := 87) entry 23 (s.readReg64 (.gpr 23) + 1)
    (add_imm initial.pc s (.gpr 23) (.gpr 23) 1) rfl rfl
  exact ⟨r86,c87⟩

def endMembersTrace (base : Address) : List Access := [mark base 90]

def endMembersState (base : Address) (s : State) :=
  let t91 := s.setPC (sitePC base 53)
  t91

theorem endMembers_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 90 s) :
    Replay initial.pc (continuation initial) s (endMembersTrace initial.pc) (endMembersState initial.pc s) ∧
      Cursor initial 53 (endMembersState initial.pc s) := by
  obtain ⟨r90,c91⟩ := cur.jumpAt (j := 53) entry (-148) rfl rfl
  exact ⟨r90,c91⟩

end Discv5.OnFindNode.ARM64
