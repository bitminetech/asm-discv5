import Proofs.Discv5TimersARM64Cells
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def expiryTrace (base addr : Address) : List Access := [⟨sitePC base 18,some (addr,8),none⟩]

def expiryState (base word : Address) (s : State) :=
  let t19 := update s 9 word (sitePC base 19)
  t19

theorem expiry_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s)
    (location : s.readReg64 (.gpr 20) + 128#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (expiryTrace initial.pc addr) (expiryState initial.pc word s) ∧
      Cursor initial 19 (expiryState initial.pc word s) := by
  obtain ⟨r18,c19⟩ := cur.load (j := 19) entry 9 20 128 addr word  (by decide) location value rfl rfl grant
  exact ⟨r18,c19⟩

def checkTimeTrace (base addr : Address) : List Access := [⟨sitePC base 30,some (addr,8),none⟩]

def checkTimeState (base word : Address) (s : State) :=
  let t31 := update s 9 word (sitePC base 31)
  t31

theorem checkTime_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 30 s)
    (location : s.readReg64 (.gpr 19) + 160#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (checkTimeTrace initial.pc addr) (checkTimeState initial.pc word s) ∧
      Cursor initial 31 (checkTimeState initial.pc word s) := by
  obtain ⟨r30,c31⟩ := cur.load (j := 31) entry 9 19 160 addr word  (by decide) location value rfl rfl grant
  exact ⟨r30,c31⟩

def plusSecondTrace (base : Address) : List Access := [mark base 33]

def plusSecondState (base : Address) (s : State) :=
  let t34 := update s 9 (s.readReg64 (.gpr 22) + 1000) (sitePC base 34)
  t34

theorem plusSecond_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s (plusSecondTrace initial.pc) (plusSecondState initial.pc s) ∧
      Cursor initial 34 (plusSecondState initial.pc s) := by
  obtain ⟨r33,c34⟩ := cur.reg (j := 34) entry 9 (s.readReg64 (.gpr 22) + 1000)
    (add_imm initial.pc s (.gpr 9) (.gpr 22) 1000) rfl rfl
  exact ⟨r33,c34⟩

def saveCheckTrace (base addr : Address) : List Access := [⟨sitePC base 34,none,some (addr,8)⟩]

def saveCheckState (base addr word : Address) (s : State) :=
  let t35 := putWord s (sitePC base 35) addr word
  t35

theorem saveCheck_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s)
    (location : s.readReg64 (.gpr 19) + 160#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (saveCheckTrace initial.pc addr) (saveCheckState initial.pc addr word s) ∧
      Cursor initial 35 (saveCheckState initial.pc addr word s) := by
  obtain ⟨r34,c35⟩ := cur.store (j := 35) entry 9 19 160 addr word location value rfl rfl grant sep
  exact ⟨r34,c35⟩

def candidatesTrace (base : Address) : List Access := [mark base 35,
  mark base 36,
  mark base 37]

def candidatesState (base : Address) (s : State) :=
  let t36 := update s 20 (s.readReg64 (.gpr 19) + 2096) (sitePC base 36)
  let t37 := update t36 21 (442) (sitePC base 37)
  let t38 := update t37 23 (0) (sitePC base 38)
  t38

theorem candidates_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) :
    Replay initial.pc (continuation initial) s (candidatesTrace initial.pc) (candidatesState initial.pc s) ∧
      Cursor initial 38 (candidatesState initial.pc s) := by
  let t36 := update s 20 (s.readReg64 (.gpr 19) + 2096) (sitePC initial.pc 36)
  let t37 := update t36 21 (442) (sitePC initial.pc 37)
  obtain ⟨r35,c36⟩ := cur.reg (j := 36) entry 20 (s.readReg64 (.gpr 19) + 2096)
    (add_imm initial.pc s (.gpr 20) (.gpr 19) 2096) rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 21 (442)
    (rfl) rfl rfl
  obtain ⟨r37,c38⟩ := c37.reg (j := 38) entry 23 (0)
    (rfl) rfl rfl
  exact ⟨r35.append (r36.append (r37)),c38⟩

def nodeTimeTrace (base addr : Address) : List Access := [⟨sitePC base 43,some (addr,8),none⟩]

def nodeTimeState (base word : Address) (s : State) :=
  let t44 := update s 9 word (sitePC base 44)
  t44

theorem nodeTime_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 43 s)
    (location : s.readReg64 (.gpr 20) + 128#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (nodeTimeTrace initial.pc addr) (nodeTimeState initial.pc word s) ∧
      Cursor initial 44 (nodeTimeState initial.pc word s) := by
  obtain ⟨r43,c44⟩ := cur.load (j := 44) entry 9 20 128 addr word  (by decide) location value rfl rfl grant
  exact ⟨r43,c44⟩

def previousTrace (base addr : Address) : List Access := [⟨sitePC base 47,some (addr,8),none⟩]

def previousState (base word : Address) (s : State) :=
  let t48 := update s 10 word (sitePC base 48)
  t48

theorem previous_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s)
    (location : s.readReg64 (.gpr 23) + 128#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (previousTrace initial.pc addr) (previousState initial.pc word s) ∧
      Cursor initial 48 (previousState initial.pc word s) := by
  obtain ⟨r47,c48⟩ := cur.load (j := 48) entry 10 23 128 addr word  (by decide) location value rfl rfl grant
  exact ⟨r47,c48⟩

def rememberTrace (base : Address) : List Access := [mark base 50]

def rememberState (base : Address) (s : State) :=
  let t51 := update s 23 (s.readReg64 (.gpr 20)) (sitePC base 51)
  t51

theorem remember_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s) :
    Replay initial.pc (continuation initial) s (rememberTrace initial.pc) (rememberState initial.pc s) ∧
      Cursor initial 51 (rememberState initial.pc s) := by
  obtain ⟨r50,c51⟩ := cur.reg (j := 51) entry 23 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc s (.gpr 23) (.gpr 20)) rfl rfl
  exact ⟨r50,c51⟩

def busyTrace (base : Address) : List Access := [mark base 62]

def busyState (base : Address) (s : State) :=
  let t63 := update s 9 (1) (sitePC base 63)
  t63

theorem busy_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) :
    Replay initial.pc (continuation initial) s (busyTrace initial.pc) (busyState initial.pc s) ∧
      Cursor initial 63 (busyState initial.pc s) := by
  obtain ⟨r62,c63⟩ := cur.reg (j := 63) entry 9 (1)
    (rfl) rfl rfl
  exact ⟨r62,c63⟩

def retryTrace (base addr : Address) : List Access := [⟨sitePC base 66,none,some (addr,8)⟩]

def retryState (base addr word : Address) (s : State) :=
  let t67 := putWord s (sitePC base 67) addr word
  t67

theorem retry_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 66 s)
    (location : s.readReg64 (.gpr 23) + 128#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (retryTrace initial.pc addr) (retryState initial.pc addr word s) ∧
      Cursor initial 67 (retryState initial.pc addr word s) := by
  obtain ⟨r66,c67⟩ := cur.store (j := 67) entry 9 23 128 addr word location value rfl rfl grant sep
  exact ⟨r66,c67⟩

def refreshTimeTrace (base addr : Address) : List Access := [⟨sitePC base 67,some (addr,8),none⟩]

def refreshTimeState (base word : Address) (s : State) :=
  let t68 := update s 9 word (sitePC base 68)
  t68

theorem refreshTime_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s)
    (location : s.readReg64 (.gpr 19) + 168#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (refreshTimeTrace initial.pc addr) (refreshTimeState initial.pc word s) ∧
      Cursor initial 68 (refreshTimeState initial.pc word s) := by
  obtain ⟨r67,c68⟩ := cur.load (j := 68) entry 9 19 168 addr word  (by decide) location value rfl rfl grant
  exact ⟨r67,c68⟩

def writeRefreshTrace (base addr : Address) : List Access := [⟨sitePC base 76,none,some (addr,8)⟩]

def writeRefreshState (base addr word : Address) (s : State) :=
  let t77 := putWord s (sitePC base 77) addr word
  t77

theorem writeRefresh_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 76 s)
    (location : s.readReg64 (.gpr 19) + 168#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (writeRefreshTrace initial.pc addr) (writeRefreshState initial.pc addr word s) ∧
      Cursor initial 77 (writeRefreshState initial.pc addr word s) := by
  obtain ⟨r76,c77⟩ := cur.store (j := 77) entry 9 19 168 addr word location value rfl rfl grant sep
  exact ⟨r76,c77⟩

def addDelayArmTrace (base : Address) : List Access := [mark base 64,
  mark base 65]

def addDelayArmState (base : Address) (s : State) :=
  let t65 := update s 9 (30000) (sitePC base 65)
  let t66 := update t65 9 (t65.readReg64 (.gpr 22) + t65.readReg64 (.gpr 9)) (sitePC base 66)
  t66

theorem addDelayArm_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) :
    Replay initial.pc (continuation initial) s (addDelayArmTrace initial.pc) (addDelayArmState initial.pc s) ∧
      Cursor initial 66 (addDelayArmState initial.pc s) := by
  let t65 := update s 9 (30000) (sitePC initial.pc 65)
  obtain ⟨r64,c65⟩ := cur.reg (j := 65) entry 9 (30000)
    (rfl) rfl rfl
  obtain ⟨r65,c66⟩ := c65.reg (j := 66) entry 9 (t65.readReg64 (.gpr 22) + t65.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t65 (.gpr 9) (.gpr 22) (.gpr 9)) rfl rfl
  exact ⟨r64.append (r65),c66⟩

end Discv5.Timers.ARM64
