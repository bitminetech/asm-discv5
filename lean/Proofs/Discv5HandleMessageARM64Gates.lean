import Proofs.Discv5HandleMessageARM64Cells

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def shortBodyJump (v : Address) := decide (v.toNat < 2)
def shortBodyTarget (v : Address) : Site := if shortBodyJump v then 82 else 13
def shortBodyTrace (base : Address) := [mark base 11, mark base 12]

def shortBodyState (base : Address) (v : Address) (s : State) :=
  (s.setPState (compareFlags v 2)).setPC (sitePC base (shortBodyTarget v))

theorem shortBody_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 11 s) (arg : s.readReg64 (.gpr 20) = v) :
    Replay initial.pc (continuation initial) s (shortBodyTrace initial.pc)
      (shortBodyState initial.pc v s) ∧ Cursor initial (shortBodyTarget v) (shortBodyState initial.pc v s) := by
  let u := (s.setPState (compareFlags v 2)).setPC (sitePC initial.pc 12)
  have cmp : (program initial.pc).evalInst instructions[11]! s = u := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) 2)).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 11 12 _ rfl]
  have first := retire_at (current := s) entry 11 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.c) = shortBodyJump v := by
    change (!(compareFlags v 2).c) = _
    rw [compare_carry]
    apply Bool.eq_iff_iff.mpr
    simp [shortBodyJump]
  have jump : (program initial.pc).evalInst instructions[12]! u = (shortBodyState initial.pc v s) := by
    change (if !u.pstate.c then u.setPC (sitePC initial.pc 12 + 280)
      else u.setPC (sitePC initial.pc 12 + 4#64)) = u.setPC (sitePC initial.pc (shortBodyTarget v))
    rw [test,site_edge _ 12 82 _ rfl,site_edge _ 12 13 _ rfl,shortBodyTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 12 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : Site := if decodeFailedJump v then 82 else 35
def decodeFailedTrace (base : Address) := [mark base 34]

def decodeFailedState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (decodeFailedTrace initial.pc)
      (decodeFailedState initial.pc v s) ∧ Cursor initial (decodeFailedTarget v) (decodeFailedState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[34]! s = (decodeFailedState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) != true then s.setPC (s.pc + 192)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (decodeFailedTarget v))
    rw [arg,cur.pc,site_edge _ 34 82 _ rfl,site_edge _ 34 35 _ rfl,decodeFailedTarget,decodeFailedJump]
    cases (v == 0#64) <;> rfl
  have path := retire_at (current := s) entry 34 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def scalarRootJump (v : Address) := !(v == 2#64)
def scalarRootTarget (v : Address) : Site := if scalarRootJump v then 82 else 42
def scalarRootTrace (base : Address) := [mark base 40, mark base 41]

def scalarRootState (base : Address) (v : Address) (s : State) :=
  (s.setPState (compareFlags v 2)).setPC (sitePC base (scalarRootTarget v))

theorem scalarRoot_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (arg : s.readReg64 (.gpr 10) = v) :
    Replay initial.pc (continuation initial) s (scalarRootTrace initial.pc)
      (scalarRootState initial.pc v s) ∧ Cursor initial (scalarRootTarget v) (scalarRootState initial.pc v s) := by
  let u := (s.setPState (compareFlags v 2)).setPC (sitePC initial.pc 41)
  have cmp : (program initial.pc).evalInst instructions[40]! s = u := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 10)) 2)).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 40 41 _ rfl]
  have first := retire_at (current := s) entry 40 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = scalarRootJump v := by
    change (!(compareFlags v 2).z) = _
    rw [compare_zero]
    apply Bool.eq_iff_iff.mpr
    simp [scalarRootJump]
  have jump : (program initial.pc).evalInst instructions[41]! u = (scalarRootState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 41 + 164)
      else u.setPC (sitePC initial.pc 41 + 4#64)) = u.setPC (sitePC initial.pc (scalarRootTarget v))
    rw [test,site_edge _ 41 82 _ rfl,site_edge _ 41 42 _ rfl,scalarRootTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 41 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def missingIdJump (v : Address) := (v == 0#64)
def missingIdTarget (v : Address) : Site := if missingIdJump v then 82 else 46
def missingIdTrace (base : Address) := [mark base 45]

def missingIdState (base : Address) (v : Address) (s : State) :=
  s.setPC (sitePC base (missingIdTarget v))

theorem missingId_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 45 s) (arg : s.readReg64 (.gpr 0) = v) :
    Replay initial.pc (continuation initial) s (missingIdTrace initial.pc)
      (missingIdState initial.pc v s) ∧ Cursor initial (missingIdTarget v) (missingIdState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[45]! s = (missingIdState initial.pc v s) := by
    change (if (s.readReg64 (.gpr 0) == 0#64) then s.setPC (s.pc + 148)
      else s.setPC (s.pc + 4#64)) = s.setPC (sitePC initial.pc (missingIdTarget v))
    rw [arg,cur.pc,site_edge _ 45 82 _ rfl,site_edge _ 45 46 _ rfl,missingIdTarget,missingIdJump]
    split <;> rfl
  have path := retire_at (current := s) entry 45 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def nestedIdJump (v : Address) := !(v == 1#64)
def nestedIdTarget (v : Address) : Site := if nestedIdJump v then 82 else 50
def nestedIdTrace (base : Address) := [mark base 48, mark base 49]

def nestedIdState (base : Address) (v : Address) (s : State) :=
  (s.setPState (compareFlags v 1)).setPC (sitePC base (nestedIdTarget v))

theorem nestedId_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) (arg : s.readReg64 (.gpr 9) = v) :
    Replay initial.pc (continuation initial) s (nestedIdTrace initial.pc)
      (nestedIdState initial.pc v s) ∧ Cursor initial (nestedIdTarget v) (nestedIdState initial.pc v s) := by
  let u := (s.setPState (compareFlags v 1)).setPC (sitePC initial.pc 49)
  have cmp : (program initial.pc).evalInst instructions[48]! s = u := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) 1)).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 48 49 _ rfl]
  have first := retire_at (current := s) entry 48 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = nestedIdJump v := by
    change (!(compareFlags v 1).z) = _
    rw [compare_zero]
    apply Bool.eq_iff_iff.mpr
    simp [nestedIdJump]
  have jump : (program initial.pc).evalInst instructions[49]! u = (nestedIdState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 49 + 132)
      else u.setPC (sitePC initial.pc 49 + 4#64)) = u.setPC (sitePC initial.pc (nestedIdTarget v))
    rw [test,site_edge _ 49 82 _ rfl,site_edge _ 49 50 _ rfl,nestedIdTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 49 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def longIdJump (v : Address) := decide (8 < v.toNat)
def longIdTarget (v : Address) : Site := if longIdJump v then 82 else 53
def longIdTrace (base : Address) := [mark base 51, mark base 52]

def longIdState (base : Address) (v : Address) (s : State) :=
  (s.setPState (compareFlags v 8)).setPC (sitePC base (longIdTarget v))

theorem longId_run {initial s : State} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) (arg : s.readReg64 (.gpr 20) = v) :
    Replay initial.pc (continuation initial) s (longIdTrace initial.pc)
      (longIdState initial.pc v s) ∧ Cursor initial (longIdTarget v) (longIdState initial.pc v s) := by
  let u := (s.setPState (compareFlags v 8)).setPC (sitePC initial.pc 52)
  have cmp : (program initial.pc).evalInst instructions[51]! s = u := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 20)) 8)).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 51 52 _ rfl]
  have first := retire_at (current := s) entry 51 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (u.pstate.c && !u.pstate.z) = longIdJump v := by
    change ((compareFlags v 8).c && !(compareFlags v 8).z) = _
    rw [compare_carry,compare_zero]
    apply Bool.eq_iff_iff.mpr
    simp [longIdJump]
    have eq : v = 8#64 ↔ v.toNat = 8 := ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    rw [eq]
    omega
  have jump : (program initial.pc).evalInst instructions[52]! u = (longIdState initial.pc v s) := by
    change (if u.pstate.c && !u.pstate.z then u.setPC (sitePC initial.pc 52 + 120)
      else u.setPC (sitePC initial.pc 52 + 4#64)) = u.setPC (sitePC initial.pc (longIdTarget v))
    rw [test,site_edge _ 52 82 _ rfl,site_edge _ 52 53 _ rfl,longIdTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 52 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def skipPingJump (v : BitVec 8) := !(v == 1#8)
def skipPingTarget (v : BitVec 8) : Site := if skipPingJump v then 67 else 65
def skipPingTrace (base : Address) := [mark base 63, mark base 64]
def skipPingFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~1#32) true).2

private theorem skipPingTest : ∀ v : BitVec 8, (!(skipPingFlags v).z) = skipPingJump v := by
  decide +kernel

def skipPingState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (skipPingFlags v)).setPC (sitePC base (skipPingTarget v))

theorem skipPing_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 63 s) (arg : s.readReg64 (.gpr 22) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (skipPingTrace initial.pc)
      (skipPingState initial.pc v s) ∧ Cursor initial (skipPingTarget v) (skipPingState initial.pc v s) := by
  let u := (s.setPState (skipPingFlags v)).setPC (sitePC initial.pc 64)
  have cmp : (program initial.pc).evalInst instructions[63]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 22)).setWidth 32).setWidth 64).setWidth 32)
      (~~~1#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 63 64 _ rfl]
    simp [u,skipPingFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at (current := s) entry 63 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = skipPingJump v := skipPingTest v
  have jump : (program initial.pc).evalInst instructions[64]! u = (skipPingState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 64 + 12)
      else u.setPC (sitePC initial.pc 64 + 4#64)) = u.setPC (sitePC initial.pc (skipPingTarget v))
    rw [test,site_edge _ 64 67 _ rfl,site_edge _ 64 65 _ rfl,skipPingTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 64 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def skipPongJump (v : BitVec 8) := !(v == 2#8)
def skipPongTarget (v : BitVec 8) : Site := if skipPongJump v then 71 else 69
def skipPongTrace (base : Address) := [mark base 67, mark base 68]
def skipPongFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~2#32) true).2

private theorem skipPongTest : ∀ v : BitVec 8, (!(skipPongFlags v).z) = skipPongJump v := by
  decide +kernel

def skipPongState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (skipPongFlags v)).setPC (sitePC base (skipPongTarget v))

theorem skipPong_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s) (arg : s.readReg64 (.gpr 22) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (skipPongTrace initial.pc)
      (skipPongState initial.pc v s) ∧ Cursor initial (skipPongTarget v) (skipPongState initial.pc v s) := by
  let u := (s.setPState (skipPongFlags v)).setPC (sitePC initial.pc 68)
  have cmp : (program initial.pc).evalInst instructions[67]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 22)).setWidth 32).setWidth 64).setWidth 32)
      (~~~2#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 67 68 _ rfl]
    simp [u,skipPongFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at (current := s) entry 67 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = skipPongJump v := skipPongTest v
  have jump : (program initial.pc).evalInst instructions[68]! u = (skipPongState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 68 + 12)
      else u.setPC (sitePC initial.pc 68 + 4#64)) = u.setPC (sitePC initial.pc (skipPongTarget v))
    rw [test,site_edge _ 68 71 _ rfl,site_edge _ 68 69 _ rfl,skipPongTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 68 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def skipFindNodeJump (v : BitVec 8) := !(v == 3#8)
def skipFindNodeTarget (v : BitVec 8) : Site := if skipFindNodeJump v then 75 else 73
def skipFindNodeTrace (base : Address) := [mark base 71, mark base 72]
def skipFindNodeFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~3#32) true).2

private theorem skipFindNodeTest : ∀ v : BitVec 8, (!(skipFindNodeFlags v).z) = skipFindNodeJump v := by
  decide +kernel

def skipFindNodeState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (skipFindNodeFlags v)).setPC (sitePC base (skipFindNodeTarget v))

theorem skipFindNode_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 71 s) (arg : s.readReg64 (.gpr 22) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (skipFindNodeTrace initial.pc)
      (skipFindNodeState initial.pc v s) ∧ Cursor initial (skipFindNodeTarget v) (skipFindNodeState initial.pc v s) := by
  let u := (s.setPState (skipFindNodeFlags v)).setPC (sitePC initial.pc 72)
  have cmp : (program initial.pc).evalInst instructions[71]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 22)).setWidth 32).setWidth 64).setWidth 32)
      (~~~3#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 71 72 _ rfl]
    simp [u,skipFindNodeFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at (current := s) entry 71 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = skipFindNodeJump v := skipFindNodeTest v
  have jump : (program initial.pc).evalInst instructions[72]! u = (skipFindNodeState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 72 + 12)
      else u.setPC (sitePC initial.pc 72 + 4#64)) = u.setPC (sitePC initial.pc (skipFindNodeTarget v))
    rw [test,site_edge _ 72 75 _ rfl,site_edge _ 72 73 _ rfl,skipFindNodeTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 72 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def skipNodesJump (v : BitVec 8) := !(v == 4#8)
def skipNodesTarget (v : BitVec 8) : Site := if skipNodesJump v then 79 else 77
def skipNodesTrace (base : Address) := [mark base 75, mark base 76]
def skipNodesFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~4#32) true).2

private theorem skipNodesTest : ∀ v : BitVec 8, (!(skipNodesFlags v).z) = skipNodesJump v := by
  decide +kernel

def skipNodesState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (skipNodesFlags v)).setPC (sitePC base (skipNodesTarget v))

theorem skipNodes_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 75 s) (arg : s.readReg64 (.gpr 22) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (skipNodesTrace initial.pc)
      (skipNodesState initial.pc v s) ∧ Cursor initial (skipNodesTarget v) (skipNodesState initial.pc v s) := by
  let u := (s.setPState (skipNodesFlags v)).setPC (sitePC initial.pc 76)
  have cmp : (program initial.pc).evalInst instructions[75]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 22)).setWidth 32).setWidth 64).setWidth 32)
      (~~~4#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 75 76 _ rfl]
    simp [u,skipNodesFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at (current := s) entry 75 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = skipNodesJump v := skipNodesTest v
  have jump : (program initial.pc).evalInst instructions[76]! u = (skipNodesState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 76 + 12)
      else u.setPC (sitePC initial.pc 76 + 4#64)) = u.setPC (sitePC initial.pc (skipNodesTarget v))
    rw [test,site_edge _ 76 79 _ rfl,site_edge _ 76 77 _ rfl,skipNodesTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 76 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

def skipTalkReqJump (v : BitVec 8) := !(v == 5#8)
def skipTalkReqTarget (v : BitVec 8) : Site := if skipTalkReqJump v then 82 else 81
def skipTalkReqTrace (base : Address) := [mark base 79, mark base 80]
def skipTalkReqFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~5#32) true).2

private theorem skipTalkReqTest : ∀ v : BitVec 8, (!(skipTalkReqFlags v).z) = skipTalkReqJump v := by
  decide +kernel

def skipTalkReqState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (skipTalkReqFlags v)).setPC (sitePC base (skipTalkReqTarget v))

theorem skipTalkReq_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 79 s) (arg : s.readReg64 (.gpr 22) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (skipTalkReqTrace initial.pc)
      (skipTalkReqState initial.pc v s) ∧ Cursor initial (skipTalkReqTarget v) (skipTalkReqState initial.pc v s) := by
  let u := (s.setPState (skipTalkReqFlags v)).setPC (sitePC initial.pc 80)
  have cmp : (program initial.pc).evalInst instructions[79]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 22)).setWidth 32).setWidth 64).setWidth 32)
      (~~~5#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 79 80 _ rfl]
    simp [u,skipTalkReqFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at (current := s) entry 79 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.z) = skipTalkReqJump v := skipTalkReqTest v
  have jump : (program initial.pc).evalInst instructions[80]! u = (skipTalkReqState initial.pc v s) := by
    change (if !u.pstate.z then u.setPC (sitePC initial.pc 80 + 8)
      else u.setPC (sitePC initial.pc 80 + 4#64)) = u.setPC (sitePC initial.pc (skipTalkReqTarget v))
    rw [test,site_edge _ 80 82 _ rfl,site_edge _ 80 81 _ rfl,skipTalkReqTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 80 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

end Discv5.HandleMessage.ARM64
