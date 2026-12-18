import Proofs.Discv5OnMessagePacketARM64Gates

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def sessionArgsTrace (base : Address) : List Access := [mark base 7,
  mark base 8,
  mark base 9,
  mark base 10,
  mark base 11]

def sessionArgsState (base : Address) (s : State) :=
  let t8 := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let t9 := update t8 19 (t8.readReg64 (.gpr 28) + 176) (sitePC base 9)
  let t10 := update t9 20 (t9.readReg64 (.gpr 28) + 32) (sitePC base 10)
  let t11 := update t10 1 (t10.readReg64 (.gpr 19)) (sitePC base 11)
  let t12 := update t11 2 (t11.readReg64 (.gpr 20)) (sitePC base 12)
  t12

theorem sessionArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (sessionArgsTrace initial.pc) (sessionArgsState initial.pc s) ∧
      Cursor initial 12 (sessionArgsState initial.pc s) := by
  let t8 := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  let t9 := update t8 19 (t8.readReg64 (.gpr 28) + 176) (sitePC initial.pc 9)
  let t10 := update t9 20 (t9.readReg64 (.gpr 28) + 32) (sitePC initial.pc 10)
  let t11 := update t10 1 (t10.readReg64 (.gpr 19)) (sitePC initial.pc 11)
  obtain ⟨r7,c8⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r8,c9⟩ := c8.reg (j := 9) entry 19 (t8.readReg64 (.gpr 28) + 176)
    (add_imm initial.pc t8 (.gpr 19) (.gpr 28) 176) rfl rfl
  obtain ⟨r9,c10⟩ := c9.reg (j := 10) entry 20 (t9.readReg64 (.gpr 28) + 32)
    (add_imm initial.pc t9 (.gpr 20) (.gpr 28) 32) rfl rfl
  obtain ⟨r10,c11⟩ := c10.reg (j := 11) entry 1 (t10.readReg64 (.gpr 19))
    (move_gpr initial.pc t10 (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r11,c12⟩ := c11.reg (j := 12) entry 2 (t11.readReg64 (.gpr 20))
    (move_gpr initial.pc t11 (.gpr 2) (.gpr 20)) rfl rfl
  exact ⟨r7.append (r8.append (r9.append (r10.append (r11)))),c12⟩

def decryptArgsTrace (base : Address) : List Access := [mark base 14,
  mark base 15,
  mark base 16,
  mark base 17,
  mark base 18,
  mark base 19,
  mark base 20]

def decryptArgsState (base : Address) (s : State) :=
  let t15 := update s 21 (s.readReg64 (.gpr 0)) (sitePC base 15)
  let t16 := update t15 0 (t15.readReg64 (.gpr 28) + 136) (sitePC base 16)
  let t17 := update t16 1 (t16.readReg64 (.gpr 21) + 88) (sitePC base 17)
  let t18 := update t17 2 (8080) (sitePC base 18)
  let t19 := update t18 2 (t18.readReg64 (.gpr 28) + t18.readReg64 (.gpr 2)) (sitePC base 19)
  let t20 := update t19 3 (5472) (sitePC base 20)
  let t21 := update t20 3 (t20.readReg64 (.gpr 28) + t20.readReg64 (.gpr 3)) (sitePC base 21)
  t21

theorem decryptArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) :
    Replay initial.pc (continuation initial) s (decryptArgsTrace initial.pc) (decryptArgsState initial.pc s) ∧
      Cursor initial 21 (decryptArgsState initial.pc s) := by
  let t15 := update s 21 (s.readReg64 (.gpr 0)) (sitePC initial.pc 15)
  let t16 := update t15 0 (t15.readReg64 (.gpr 28) + 136) (sitePC initial.pc 16)
  let t17 := update t16 1 (t16.readReg64 (.gpr 21) + 88) (sitePC initial.pc 17)
  let t18 := update t17 2 (8080) (sitePC initial.pc 18)
  let t19 := update t18 2 (t18.readReg64 (.gpr 28) + t18.readReg64 (.gpr 2)) (sitePC initial.pc 19)
  let t20 := update t19 3 (5472) (sitePC initial.pc 20)
  obtain ⟨r14,c15⟩ := cur.reg (j := 15) entry 21 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 21) (.gpr 0)) rfl rfl
  obtain ⟨r15,c16⟩ := c15.reg (j := 16) entry 0 (t15.readReg64 (.gpr 28) + 136)
    (add_imm initial.pc t15 (.gpr 0) (.gpr 28) 136) rfl rfl
  obtain ⟨r16,c17⟩ := c16.reg (j := 17) entry 1 (t16.readReg64 (.gpr 21) + 88)
    (add_imm initial.pc t16 (.gpr 1) (.gpr 21) 88) rfl rfl
  obtain ⟨r17,c18⟩ := c17.reg (j := 18) entry 2 (8080)
    rfl rfl rfl
  obtain ⟨r18,c19⟩ := c18.reg (j := 19) entry 2 (t18.readReg64 (.gpr 28) + t18.readReg64 (.gpr 2))
    (Discv5.Action.ARM64.add_gpr initial.pc t18 (.gpr 2) (.gpr 28) (.gpr 2)) rfl rfl
  obtain ⟨r19,c20⟩ := c19.reg (j := 20) entry 3 (5472)
    rfl rfl rfl
  obtain ⟨r20,c21⟩ := c20.reg (j := 21) entry 3 (t20.readReg64 (.gpr 28) + t20.readReg64 (.gpr 3))
    (Discv5.Action.ARM64.add_gpr initial.pc t20 (.gpr 3) (.gpr 28) (.gpr 3)) rfl rfl
  exact ⟨r14.append (r15.append (r16.append (r17.append (r18.append (r19.append (r20)))))),c21⟩

def loadNowTrace (base addr : Address) : List Access := [⟨sitePC base 23,some (addr,8),none⟩]

def loadNowState (base word : Address) (s : State) :=
  let t24 := update s 9 word (sitePC base 24)
  t24

theorem loadNow_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s)
    (location : s.readReg64 (.gpr 28) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (loadNowTrace initial.pc addr) (loadNowState initial.pc word s) ∧
      Cursor initial 24 (loadNowState initial.pc word s) := by
  obtain ⟨r23,c24⟩ := cur.load (j := 24) entry 9 28 24 addr word (by decide) location value rfl rfl grant
  exact ⟨r23,c24⟩

def tickTrace (base : Address) : List Access := [mark base 24]

def tickState (base : Address) (s : State) :=
  let t25 := update s 9 (s.readReg64 (.gpr 9) + 1) (sitePC base 25)
  t25

theorem tick_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s (tickTrace initial.pc) (tickState initial.pc s) ∧
      Cursor initial 25 (tickState initial.pc s) := by
  obtain ⟨r24,c25⟩ := cur.reg (j := 25) entry 9 (s.readReg64 (.gpr 9) + 1)
    (add_imm initial.pc s (.gpr 9) (.gpr 9) 1) rfl rfl
  exact ⟨r24,c25⟩

def refreshTrace (base addr : Address) : List Access := [⟨sitePC base 25,none,some (addr,8)⟩]

def refreshState (base addr word : Address) (s : State) :=
  let t26 := putWord s (sitePC base 26) addr word
  t26

theorem refresh_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s)
    (location : s.readReg64 (.gpr 21) + 64#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (refreshTrace initial.pc addr) (refreshState initial.pc addr word s) ∧
      Cursor initial 26 (refreshState initial.pc addr word s) := by
  obtain ⟨r25,c26⟩ := cur.store (j := 26) entry 9 21 64 addr word location value rfl rfl grant sep
  exact ⟨r25,c26⟩

def dispatchArgsTrace (base : Address) : List Access := [mark base 26]

def dispatchArgsState (base : Address) (s : State) :=
  let t27 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 27)
  t27

theorem dispatchArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (dispatchArgsTrace initial.pc) (dispatchArgsState initial.pc s) ∧
      Cursor initial 27 (dispatchArgsState initial.pc s) := by
  obtain ⟨r26,c27⟩ := cur.reg (j := 27) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  exact ⟨r26,c27⟩

def probeArgsTrace (base : Address) : List Access := [mark base 29,
  mark base 30,
  mark base 31,
  mark base 32]

def probeArgsState (base : Address) (s : State) :=
  let t30 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 30)
  let t31 := update t30 1 (t30.readReg64 (.gpr 19)) (sitePC base 31)
  let t32 := update t31 2 (t31.readReg64 (.gpr 20)) (sitePC base 32)
  let t33 := update t32 3 (0) (sitePC base 33)
  t33

theorem probeArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s (probeArgsTrace initial.pc) (probeArgsState initial.pc s) ∧
      Cursor initial 33 (probeArgsState initial.pc s) := by
  let t30 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 30)
  let t31 := update t30 1 (t30.readReg64 (.gpr 19)) (sitePC initial.pc 31)
  let t32 := update t31 2 (t31.readReg64 (.gpr 20)) (sitePC initial.pc 32)
  obtain ⟨r29,c30⟩ := cur.reg (j := 30) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r30,c31⟩ := c30.reg (j := 31) entry 1 (t30.readReg64 (.gpr 19))
    (move_gpr initial.pc t30 (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r31,c32⟩ := c31.reg (j := 32) entry 2 (t31.readReg64 (.gpr 20))
    (move_gpr initial.pc t31 (.gpr 2) (.gpr 20)) rfl rfl
  obtain ⟨r32,c33⟩ := c32.reg (j := 33) entry 3 (0)
    rfl rfl rfl
  exact ⟨r29.append (r30.append (r31.append (r32))),c33⟩

def keepSlotTrace (base : Address) : List Access := [mark base 34]

def keepSlotState (base : Address) (s : State) :=
  let t35 := update s 21 (s.readReg64 (.gpr 0)) (sitePC base 35)
  t35

theorem keepSlot_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) :
    Replay initial.pc (continuation initial) s (keepSlotTrace initial.pc) (keepSlotState initial.pc s) ∧
      Cursor initial 35 (keepSlotState initial.pc s) := by
  obtain ⟨r34,c35⟩ := cur.reg (j := 35) entry 21 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 21) (.gpr 0)) rfl rfl
  exact ⟨r34,c35⟩

def allocateArgsTrace (base : Address) : List Access := [mark base 36,
  mark base 37,
  mark base 38,
  mark base 39]

def allocateArgsState (base : Address) (s : State) :=
  let t37 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 37)
  let t38 := update t37 1 (t37.readReg64 (.gpr 19)) (sitePC base 38)
  let t39 := update t38 2 (t38.readReg64 (.gpr 20)) (sitePC base 39)
  let t40 := update t39 3 (1) (sitePC base 40)
  t40

theorem allocateArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) :
    Replay initial.pc (continuation initial) s (allocateArgsTrace initial.pc) (allocateArgsState initial.pc s) ∧
      Cursor initial 40 (allocateArgsState initial.pc s) := by
  let t37 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 37)
  let t38 := update t37 1 (t37.readReg64 (.gpr 19)) (sitePC initial.pc 38)
  let t39 := update t38 2 (t38.readReg64 (.gpr 20)) (sitePC initial.pc 39)
  obtain ⟨r36,c37⟩ := cur.reg (j := 37) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r37,c38⟩ := c37.reg (j := 38) entry 1 (t37.readReg64 (.gpr 19))
    (move_gpr initial.pc t37 (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r38,c39⟩ := c38.reg (j := 39) entry 2 (t38.readReg64 (.gpr 20))
    (move_gpr initial.pc t38 (.gpr 2) (.gpr 20)) rfl rfl
  obtain ⟨r39,c40⟩ := c39.reg (j := 40) entry 3 (1)
    rfl rfl rfl
  exact ⟨r36.append (r37.append (r38.append (r39))),c40⟩

def createArgsTrace (base : Address) : List Access := [mark base 41,
  mark base 42,
  mark base 43]

def createArgsState (base : Address) (s : State) :=
  let t42 := update s 21 (s.readReg64 (.gpr 0)) (sitePC base 42)
  let t43 := update t42 1 (t42.readReg64 (.gpr 21)) (sitePC base 43)
  let t44 := update t43 0 (t43.readReg64 (.gpr 28)) (sitePC base 44)
  t44

theorem createArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) :
    Replay initial.pc (continuation initial) s (createArgsTrace initial.pc) (createArgsState initial.pc s) ∧
      Cursor initial 44 (createArgsState initial.pc s) := by
  let t42 := update s 21 (s.readReg64 (.gpr 0)) (sitePC initial.pc 42)
  let t43 := update t42 1 (t42.readReg64 (.gpr 21)) (sitePC initial.pc 43)
  obtain ⟨r41,c42⟩ := cur.reg (j := 42) entry 21 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 21) (.gpr 0)) rfl rfl
  obtain ⟨r42,c43⟩ := c42.reg (j := 43) entry 1 (t42.readReg64 (.gpr 21))
    (move_gpr initial.pc t42 (.gpr 1) (.gpr 21)) rfl rfl
  obtain ⟨r43,c44⟩ := c43.reg (j := 44) entry 0 (t43.readReg64 (.gpr 28))
    (move_gpr initial.pc t43 (.gpr 0) (.gpr 28)) rfl rfl
  exact ⟨r41.append (r42.append (r43)),c44⟩

def sendArgsTrace (base : Address) : List Access := [mark base 45,
  mark base 46]

def sendArgsState (base : Address) (s : State) :=
  let t46 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 46)
  let t47 := update t46 1 (t46.readReg64 (.gpr 21)) (sitePC base 47)
  t47

theorem sendArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 45 s) :
    Replay initial.pc (continuation initial) s (sendArgsTrace initial.pc) (sendArgsState initial.pc s) ∧
      Cursor initial 47 (sendArgsState initial.pc s) := by
  let t46 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 46)
  obtain ⟨r45,c46⟩ := cur.reg (j := 46) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r46,c47⟩ := c46.reg (j := 47) entry 1 (t46.readReg64 (.gpr 21))
    (move_gpr initial.pc t46 (.gpr 1) (.gpr 21)) rfl rfl
  exact ⟨r45.append (r46),c47⟩

end Discv5.OnMessagePacket.ARM64
