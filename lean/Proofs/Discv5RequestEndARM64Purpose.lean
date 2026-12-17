import Proofs.Discv5RequestEndARM64Reads

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def checkPeerJump (v : BitVec 8) := !(v == 2#8)
def checkPeerTarget (v : BitVec 8) : Site := if checkPeerJump v then 38 else 14
def checkPeerTrace (base : Address) : List Access := [mark base 12,mark base 13]

def checkPeerFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~2#32) true).2

private theorem checkPeerTest : ∀ v : BitVec 8, (!(checkPeerFlags v).z) = checkPeerJump v := by
  decide +kernel

def checkPeerState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (checkPeerFlags v)).setPC (sitePC base (checkPeerTarget v))

theorem checkPeer_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s) (arg : s.readReg64 (.gpr 21) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (checkPeerTrace initial.pc) (checkPeerState initial.pc v s) ∧
      Cursor initial (checkPeerTarget v) (checkPeerState initial.pc v s) := by
  let u := (s.setPState (checkPeerFlags v)).setPC (sitePC initial.pc 13)
  have cmp : (program initial.pc).evalInst instructions[12]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 21)).setWidth 32).setWidth 64).setWidth 32)
      (~~~2#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 12 13 _ rfl]
    simp [u,checkPeerFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at entry 12 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = checkPeerJump v := checkPeerTest v
  have jump : (program initial.pc).evalInst instructions[13]! u = checkPeerState initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 13 + 100)
      else u.setPC (sitePC initial.pc 13 + 4#64)) = u.setPC (sitePC initial.pc (checkPeerTarget v))
    rw [test,site_edge _ 13 38 _ rfl,site_edge _ 13 14 _ rfl,checkPeerTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 13 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def lookupJump (v : BitVec 8) := !(v == 1#8)
def lookupTarget (v : BitVec 8) : Site := if lookupJump v then 64 else 40
def lookupTrace (base : Address) : List Access := [mark base 38,mark base 39]

def lookupFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem lookupTest : ∀ v : BitVec 8, (!(lookupFlags v).z) = lookupJump v := by
  decide +kernel

def lookupState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (lookupFlags v)).setPC (sitePC base (lookupTarget v))

theorem lookup_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (arg : s.readReg64 (.gpr 21) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc v s) ∧
      Cursor initial (lookupTarget v) (lookupState initial.pc v s) := by
  let u := (s.setPState (lookupFlags v)).setPC (sitePC initial.pc 39)
  have cmp : (program initial.pc).evalInst instructions[38]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 21)).setWidth 32).setWidth 64).setWidth 32)
      (~~~1#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 38 39 _ rfl]
    simp [u,lookupFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at entry 38 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = lookupJump v := lookupTest v
  have jump : (program initial.pc).evalInst instructions[39]! u = lookupState initial.pc v s := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 39 + 100)
      else u.setPC (sitePC initial.pc 39 + 4#64)) = u.setPC (sitePC initial.pc (lookupTarget v))
    rw [test,site_edge _ 39 64 _ rfl,site_edge _ 39 40 _ rfl,lookupTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 39 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

end Discv5.RequestEnd.ARM64
