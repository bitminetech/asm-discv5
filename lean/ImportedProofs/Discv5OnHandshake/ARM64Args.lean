import ImportedProofs.Discv5OnHandshake.ARM64Cells

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def workTrace (base : Address) : List Access := [mark base 7]

def workState (base : Address) (s : State) :=
  let t8 := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  t8

theorem work_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (workTrace initial.pc) (workState initial.pc s) ∧
      Cursor initial 8 (workState initial.pc s) := by
  obtain ⟨r7,c8⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  exact ⟨r7,c8⟩

def probeArgsTrace (base : Address) : List Access := [mark base 9, mark base 10, mark base 11, mark base 12]

def probeArgsState (base : Address) (s : State) :=
  let t10 := update s 22 (s.readReg64 (.gpr 28) + 176) (sitePC base 10)
  let t11 := update t10 1 (t10.readReg64 (.gpr 22)) (sitePC base 11)
  let t12 := update t11 2 (t11.readReg64 (.gpr 28) + 32) (sitePC base 12)
  let t13 := update t12 3 (0) (sitePC base 13)
  t13

theorem probeArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s) :
    Replay initial.pc (continuation initial) s (probeArgsTrace initial.pc) (probeArgsState initial.pc s) ∧
      Cursor initial 13 (probeArgsState initial.pc s) := by
  let t10 := update s 22 (s.readReg64 (.gpr 28) + 176) (sitePC initial.pc 10)
  let t11 := update t10 1 (t10.readReg64 (.gpr 22)) (sitePC initial.pc 11)
  let t12 := update t11 2 (t11.readReg64 (.gpr 28) + 32) (sitePC initial.pc 12)
  obtain ⟨r9,c10⟩ := cur.reg (j := 10) entry 22 (s.readReg64 (.gpr 28) + 176)
    (add_imm initial.pc s (.gpr 22) (.gpr 28) 176) rfl rfl
  obtain ⟨r10,c11⟩ := c10.reg (j := 11) entry 1 (t10.readReg64 (.gpr 22))
    (move_gpr initial.pc t10 (.gpr 1) (.gpr 22)) rfl rfl
  obtain ⟨r11,c12⟩ := c11.reg (j := 12) entry 2 (t11.readReg64 (.gpr 28) + 32)
    (add_imm initial.pc t11 (.gpr 2) (.gpr 28) 32) rfl rfl
  obtain ⟨r12,c13⟩ := c12.reg (j := 13) entry 3 (0)
    rfl rfl rfl
  exact ⟨r9.append (r10.append (r11.append (r12))),c13⟩

def keepSlotTrace (base : Address) : List Access := [mark base 15, mark base 16]

def keepSlotState (base : Address) (s : State) :=
  let t16 := update s 19 (s.readReg64 (.gpr 0)) (sitePC base 16)
  let t17 := update t16 23 (0) (sitePC base 17)
  t17

theorem keepSlot_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s) :
    Replay initial.pc (continuation initial) s (keepSlotTrace initial.pc) (keepSlotState initial.pc s) ∧
      Cursor initial 17 (keepSlotState initial.pc s) := by
  let t16 := update s 19 (s.readReg64 (.gpr 0)) (sitePC initial.pc 16)
  obtain ⟨r15,c16⟩ := cur.reg (j := 16) entry 19 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 19) (.gpr 0)) rfl rfl
  obtain ⟨r16,c17⟩ := c16.reg (j := 17) entry 23 (0)
    rfl rfl rfl
  exact ⟨r15.append (r16),c17⟩

def reserveTrace (base : Address) : List Access := [mark base 19, mark base 20, mark base 21]

def reserveState (base : Address) (s : State) :=
  let t20 := update s 1 (13536) (sitePC base 20)
  let t21 := update t20 1 (t20.readReg64 (.gpr 28) + t20.readReg64 (.gpr 1)) (sitePC base 21)
  let t22 := update t21 9 (10240) (sitePC base 22)
  t22

theorem reserve_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s) :
    Replay initial.pc (continuation initial) s (reserveTrace initial.pc) (reserveState initial.pc s) ∧
      Cursor initial 22 (reserveState initial.pc s) := by
  let t20 := update s 1 (13536) (sitePC initial.pc 20)
  let t21 := update t20 1 (t20.readReg64 (.gpr 28) + t20.readReg64 (.gpr 1)) (sitePC initial.pc 21)
  obtain ⟨r19,c20⟩ := cur.reg (j := 20) entry 1 (13536)
    rfl rfl rfl
  obtain ⟨r20,c21⟩ := c20.reg (j := 21) entry 1 (t20.readReg64 (.gpr 28) + t20.readReg64 (.gpr 1))
    (Discv5.Action.ARM64.add_gpr initial.pc t20 (.gpr 1) (.gpr 28) (.gpr 1)) rfl rfl
  obtain ⟨r21,c22⟩ := c21.reg (j := 22) entry 9 (10240)
    rfl rfl rfl
  exact ⟨r19.append (r20.append (r21)),c22⟩

def decodeArgsTrace (base : Address) : List Access := [mark base 23, mark base 24, mark base 25]

def decodeArgsState (base : Address) (s : State) :=
  let t24 := update s 0 (s.readReg64 (.gpr 28) + 336) (sitePC base 24)
  let t25 := update t24 2 (2264) (sitePC base 25)
  let t26 := update t25 2 (t25.readReg64 (.gpr 28) + t25.readReg64 (.gpr 2)) (sitePC base 26)
  t26

theorem decodeArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) :
    Replay initial.pc (continuation initial) s (decodeArgsTrace initial.pc) (decodeArgsState initial.pc s) ∧
      Cursor initial 26 (decodeArgsState initial.pc s) := by
  let t24 := update s 0 (s.readReg64 (.gpr 28) + 336) (sitePC initial.pc 24)
  let t25 := update t24 2 (2264) (sitePC initial.pc 25)
  obtain ⟨r23,c24⟩ := cur.reg (j := 24) entry 0 (s.readReg64 (.gpr 28) + 336)
    (add_imm initial.pc s (.gpr 0) (.gpr 28) 336) rfl rfl
  obtain ⟨r24,c25⟩ := c24.reg (j := 25) entry 2 (2264)
    rfl rfl rfl
  obtain ⟨r25,c26⟩ := c25.reg (j := 26) entry 2 (t25.readReg64 (.gpr 28) + t25.readReg64 (.gpr 2))
    (Discv5.Action.ARM64.add_gpr initial.pc t25 (.gpr 2) (.gpr 28) (.gpr 2)) rfl rfl
  exact ⟨r23.append (r24.append (r25)),c26⟩

def equalArgsTrace (base : Address) : List Access := [mark base 28, mark base 29, mark base 30, mark base 31]

def equalArgsState (base : Address) (s : State) :=
  let t29 := update s 0 (2264) (sitePC base 29)
  let t30 := update t29 0 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 0)) (sitePC base 30)
  let t31 := update t30 1 (t30.readReg64 (.gpr 22)) (sitePC base 31)
  let t32 := update t31 2 (32) (sitePC base 32)
  t32

theorem equalArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s (equalArgsTrace initial.pc) (equalArgsState initial.pc s) ∧
      Cursor initial 32 (equalArgsState initial.pc s) := by
  let t29 := update s 0 (2264) (sitePC initial.pc 29)
  let t30 := update t29 0 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 0)) (sitePC initial.pc 30)
  let t31 := update t30 1 (t30.readReg64 (.gpr 22)) (sitePC initial.pc 31)
  obtain ⟨r28,c29⟩ := cur.reg (j := 29) entry 0 (2264)
    rfl rfl rfl
  obtain ⟨r29,c30⟩ := c29.reg (j := 30) entry 0 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 0))
    (Discv5.Action.ARM64.add_gpr initial.pc t29 (.gpr 0) (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r30,c31⟩ := c30.reg (j := 31) entry 1 (t30.readReg64 (.gpr 22))
    (move_gpr initial.pc t30 (.gpr 1) (.gpr 22)) rfl rfl
  obtain ⟨r31,c32⟩ := c31.reg (j := 32) entry 2 (32)
    rfl rfl rfl
  exact ⟨r28.append (r29.append (r30.append (r31))),c32⟩

def fromRecordTrace (base : Address) : List Access := [mark base 34, mark base 35, mark base 36]

def fromRecordState (base : Address) (s : State) :=
  let t35 := update s 20 (2296) (sitePC base 35)
  let t36 := update t35 20 (t35.readReg64 (.gpr 28) + t35.readReg64 (.gpr 20)) (sitePC base 36)
  let t37 := update t36 23 (1) (sitePC base 37)
  t37

theorem fromRecord_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) :
    Replay initial.pc (continuation initial) s (fromRecordTrace initial.pc) (fromRecordState initial.pc s) ∧
      Cursor initial 37 (fromRecordState initial.pc s) := by
  let t35 := update s 20 (2296) (sitePC initial.pc 35)
  let t36 := update t35 20 (t35.readReg64 (.gpr 28) + t35.readReg64 (.gpr 20)) (sitePC initial.pc 36)
  obtain ⟨r34,c35⟩ := cur.reg (j := 35) entry 20 (2296)
    rfl rfl rfl
  obtain ⟨r35,c36⟩ := c35.reg (j := 36) entry 20 (t35.readReg64 (.gpr 28) + t35.readReg64 (.gpr 20))
    (Discv5.Action.ARM64.add_gpr initial.pc t35 (.gpr 20) (.gpr 28) (.gpr 20)) rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 23 (1)
    rfl rfl rfl
  exact ⟨r34.append (r35.append (r36)),c37⟩

def nodeArgsTrace (base : Address) : List Access := [mark base 38, mark base 39]

def nodeArgsState (base : Address) (s : State) :=
  let t39 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 39)
  let t40 := update t39 1 (t39.readReg64 (.gpr 22)) (sitePC base 40)
  t40

theorem nodeArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) :
    Replay initial.pc (continuation initial) s (nodeArgsTrace initial.pc) (nodeArgsState initial.pc s) ∧
      Cursor initial 40 (nodeArgsState initial.pc s) := by
  let t39 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 39)
  obtain ⟨r38,c39⟩ := cur.reg (j := 39) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r39,c40⟩ := c39.reg (j := 40) entry 1 (t39.readReg64 (.gpr 22))
    (move_gpr initial.pc t39 (.gpr 1) (.gpr 22)) rfl rfl
  exact ⟨r38.append (r39),c40⟩

def fromCacheTrace (base : Address) : List Access := [mark base 42]

def fromCacheState (base : Address) (s : State) :=
  let t43 := update s 20 (s.readReg64 (.gpr 0) + 32) (sitePC base 43)
  t43

theorem fromCache_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) :
    Replay initial.pc (continuation initial) s (fromCacheTrace initial.pc) (fromCacheState initial.pc s) ∧
      Cursor initial 43 (fromCacheState initial.pc s) := by
  obtain ⟨r42,c43⟩ := cur.reg (j := 43) entry 20 (s.readReg64 (.gpr 0) + 32)
    (add_imm initial.pc s (.gpr 20) (.gpr 0) 32) rfl rfl
  exact ⟨r42,c43⟩

def verifyArgsTrace (base : Address) : List Access := [mark base 43, mark base 44, mark base 45, mark base 46, mark base 47, mark base 48]

def verifyArgsState (base : Address) (s : State) :=
  let t44 := update s 0 (s.readReg64 (.gpr 20)) (sitePC base 44)
  let t45 := update t44 1 (t44.readReg64 (.gpr 19) + 72) (sitePC base 45)
  let t46 := update t45 2 (t45.readReg64 (.gpr 28) + 136) (sitePC base 46)
  let t47 := update t46 3 (t46.readReg64 (.gpr 21) + 72) (sitePC base 47)
  let t48 := update t47 4 (11016) (sitePC base 48)
  let t49 := update t48 4 (t48.readReg64 (.gpr 28) + t48.readReg64 (.gpr 4)) (sitePC base 49)
  t49

theorem verifyArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 43 s) :
    Replay initial.pc (continuation initial) s (verifyArgsTrace initial.pc) (verifyArgsState initial.pc s) ∧
      Cursor initial 49 (verifyArgsState initial.pc s) := by
  let t44 := update s 0 (s.readReg64 (.gpr 20)) (sitePC initial.pc 44)
  let t45 := update t44 1 (t44.readReg64 (.gpr 19) + 72) (sitePC initial.pc 45)
  let t46 := update t45 2 (t45.readReg64 (.gpr 28) + 136) (sitePC initial.pc 46)
  let t47 := update t46 3 (t46.readReg64 (.gpr 21) + 72) (sitePC initial.pc 47)
  let t48 := update t47 4 (11016) (sitePC initial.pc 48)
  obtain ⟨r43,c44⟩ := cur.reg (j := 44) entry 0 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc s (.gpr 0) (.gpr 20)) rfl rfl
  obtain ⟨r44,c45⟩ := c44.reg (j := 45) entry 1 (t44.readReg64 (.gpr 19) + 72)
    (add_imm initial.pc t44 (.gpr 1) (.gpr 19) 72) rfl rfl
  obtain ⟨r45,c46⟩ := c45.reg (j := 46) entry 2 (t45.readReg64 (.gpr 28) + 136)
    (add_imm initial.pc t45 (.gpr 2) (.gpr 28) 136) rfl rfl
  obtain ⟨r46,c47⟩ := c46.reg (j := 47) entry 3 (t46.readReg64 (.gpr 21) + 72)
    (add_imm initial.pc t46 (.gpr 3) (.gpr 21) 72) rfl rfl
  obtain ⟨r47,c48⟩ := c47.reg (j := 48) entry 4 (11016)
    rfl rfl rfl
  obtain ⟨r48,c49⟩ := c48.reg (j := 49) entry 4 (t48.readReg64 (.gpr 28) + t48.readReg64 (.gpr 4))
    (Discv5.Action.ARM64.add_gpr initial.pc t48 (.gpr 4) (.gpr 28) (.gpr 4)) rfl rfl
  exact ⟨r43.append (r44.append (r45.append (r46.append (r47.append (r48))))),c49⟩

def resultAddrTrace (base : Address) : List Access := [mark base 51, mark base 52]

def resultAddrState (base : Address) (s : State) :=
  let t52 := update s 9 (11016) (sitePC base 52)
  let t53 := update t52 9 (t52.readReg64 (.gpr 28) + t52.readReg64 (.gpr 9)) (sitePC base 53)
  t53

theorem resultAddr_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) :
    Replay initial.pc (continuation initial) s (resultAddrTrace initial.pc) (resultAddrState initial.pc s) ∧
      Cursor initial 53 (resultAddrState initial.pc s) := by
  let t52 := update s 9 (11016) (sitePC initial.pc 52)
  obtain ⟨r51,c52⟩ := cur.reg (j := 52) entry 9 (11016)
    rfl rfl rfl
  obtain ⟨r52,c53⟩ := c52.reg (j := 53) entry 9 (t52.readReg64 (.gpr 28) + t52.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t52 (.gpr 9) (.gpr 28) (.gpr 9)) rfl rfl
  exact ⟨r51.append (r52),c53⟩

def senderArgsTrace (base : Address) : List Access := [mark base 56, mark base 57, mark base 58, mark base 59]

def senderArgsState (base : Address) (s : State) :=
  let t57 := update s 0 (11024) (sitePC base 57)
  let t58 := update t57 0 (t57.readReg64 (.gpr 28) + t57.readReg64 (.gpr 0)) (sitePC base 58)
  let t59 := update t58 1 (t58.readReg64 (.gpr 22)) (sitePC base 59)
  let t60 := update t59 2 (32) (sitePC base 60)
  t60

theorem senderArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) :
    Replay initial.pc (continuation initial) s (senderArgsTrace initial.pc) (senderArgsState initial.pc s) ∧
      Cursor initial 60 (senderArgsState initial.pc s) := by
  let t57 := update s 0 (11024) (sitePC initial.pc 57)
  let t58 := update t57 0 (t57.readReg64 (.gpr 28) + t57.readReg64 (.gpr 0)) (sitePC initial.pc 58)
  let t59 := update t58 1 (t58.readReg64 (.gpr 22)) (sitePC initial.pc 59)
  obtain ⟨r56,c57⟩ := cur.reg (j := 57) entry 0 (11024)
    rfl rfl rfl
  obtain ⟨r57,c58⟩ := c57.reg (j := 58) entry 0 (t57.readReg64 (.gpr 28) + t57.readReg64 (.gpr 0))
    (Discv5.Action.ARM64.add_gpr initial.pc t57 (.gpr 0) (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r58,c59⟩ := c58.reg (j := 59) entry 1 (t58.readReg64 (.gpr 22))
    (move_gpr initial.pc t58 (.gpr 1) (.gpr 22)) rfl rfl
  obtain ⟨r59,c60⟩ := c59.reg (j := 60) entry 2 (32)
    rfl rfl rfl
  exact ⟨r56.append (r57.append (r58.append (r59))),c60⟩

def recipientArgsTrace (base : Address) : List Access := [mark base 61, mark base 62]

def recipientArgsState (base : Address) (s : State) :=
  let t62 := update s 1 (s.readReg64 (.gpr 21) + 72) (sitePC base 62)
  let t63 := update t62 2 (32) (sitePC base 63)
  t63

theorem recipientArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 61 s) :
    Replay initial.pc (continuation initial) s (recipientArgsTrace initial.pc) (recipientArgsState initial.pc s) ∧
      Cursor initial 63 (recipientArgsState initial.pc s) := by
  let t62 := update s 1 (s.readReg64 (.gpr 21) + 72) (sitePC initial.pc 62)
  obtain ⟨r61,c62⟩ := cur.reg (j := 62) entry 1 (s.readReg64 (.gpr 21) + 72)
    (add_imm initial.pc s (.gpr 1) (.gpr 21) 72) rfl rfl
  obtain ⟨r62,c63⟩ := c62.reg (j := 63) entry 2 (32)
    rfl rfl rfl
  exact ⟨r61.append (r62),c63⟩

def deriveArgsTrace (base : Address) : List Access := [mark base 64, mark base 65, mark base 66, mark base 67, mark base 68, mark base 69, mark base 70]

def deriveArgsState (base : Address) (s : State) :=
  let t65 := update s 0 (s.readReg64 (.gpr 21) + 0) (sitePC base 65)
  let t66 := update t65 1 (t65.readReg64 (.gpr 28) + 296) (sitePC base 66)
  let t67 := update t66 2 (t66.readReg64 (.gpr 19) + 72) (sitePC base 67)
  let t68 := update t67 3 (11024) (sitePC base 68)
  let t69 := update t68 3 (t68.readReg64 (.gpr 28) + t68.readReg64 (.gpr 3)) (sitePC base 69)
  let t70 := update t69 4 (13064) (sitePC base 70)
  let t71 := update t70 4 (t70.readReg64 (.gpr 28) + t70.readReg64 (.gpr 4)) (sitePC base 71)
  t71

theorem deriveArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) :
    Replay initial.pc (continuation initial) s (deriveArgsTrace initial.pc) (deriveArgsState initial.pc s) ∧
      Cursor initial 71 (deriveArgsState initial.pc s) := by
  let t65 := update s 0 (s.readReg64 (.gpr 21) + 0) (sitePC initial.pc 65)
  let t66 := update t65 1 (t65.readReg64 (.gpr 28) + 296) (sitePC initial.pc 66)
  let t67 := update t66 2 (t66.readReg64 (.gpr 19) + 72) (sitePC initial.pc 67)
  let t68 := update t67 3 (11024) (sitePC initial.pc 68)
  let t69 := update t68 3 (t68.readReg64 (.gpr 28) + t68.readReg64 (.gpr 3)) (sitePC initial.pc 69)
  let t70 := update t69 4 (13064) (sitePC initial.pc 70)
  obtain ⟨r64,c65⟩ := cur.reg (j := 65) entry 0 (s.readReg64 (.gpr 21) + 0)
    (add_imm initial.pc s (.gpr 0) (.gpr 21) 0) rfl rfl
  obtain ⟨r65,c66⟩ := c65.reg (j := 66) entry 1 (t65.readReg64 (.gpr 28) + 296)
    (add_imm initial.pc t65 (.gpr 1) (.gpr 28) 296) rfl rfl
  obtain ⟨r66,c67⟩ := c66.reg (j := 67) entry 2 (t66.readReg64 (.gpr 19) + 72)
    (add_imm initial.pc t66 (.gpr 2) (.gpr 19) 72) rfl rfl
  obtain ⟨r67,c68⟩ := c67.reg (j := 68) entry 3 (11024)
    rfl rfl rfl
  obtain ⟨r68,c69⟩ := c68.reg (j := 69) entry 3 (t68.readReg64 (.gpr 28) + t68.readReg64 (.gpr 3))
    (Discv5.Action.ARM64.add_gpr initial.pc t68 (.gpr 3) (.gpr 28) (.gpr 3)) rfl rfl
  obtain ⟨r69,c70⟩ := c69.reg (j := 70) entry 4 (13064)
    rfl rfl rfl
  obtain ⟨r70,c71⟩ := c70.reg (j := 71) entry 4 (t70.readReg64 (.gpr 28) + t70.readReg64 (.gpr 4))
    (Discv5.Action.ARM64.add_gpr initial.pc t70 (.gpr 4) (.gpr 28) (.gpr 4)) rfl rfl
  exact ⟨r64.append (r65.append (r66.append (r67.append (r68.append (r69.append (r70)))))),c71⟩

def openArgsTrace (base : Address) : List Access := [mark base 73, mark base 74, mark base 75, mark base 76, mark base 77, mark base 78, mark base 79]

def openArgsState (base : Address) (s : State) :=
  let t74 := update s 0 (s.readReg64 (.gpr 28) + 136) (sitePC base 74)
  let t75 := update t74 1 (13064) (sitePC base 75)
  let t76 := update t75 1 (t75.readReg64 (.gpr 28) + t75.readReg64 (.gpr 1)) (sitePC base 76)
  let t77 := update t76 2 (8080) (sitePC base 77)
  let t78 := update t77 2 (t77.readReg64 (.gpr 28) + t77.readReg64 (.gpr 2)) (sitePC base 78)
  let t79 := update t78 3 (5472) (sitePC base 79)
  let t80 := update t79 3 (t79.readReg64 (.gpr 28) + t79.readReg64 (.gpr 3)) (sitePC base 80)
  t80

theorem openArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 73 s) :
    Replay initial.pc (continuation initial) s (openArgsTrace initial.pc) (openArgsState initial.pc s) ∧
      Cursor initial 80 (openArgsState initial.pc s) := by
  let t74 := update s 0 (s.readReg64 (.gpr 28) + 136) (sitePC initial.pc 74)
  let t75 := update t74 1 (13064) (sitePC initial.pc 75)
  let t76 := update t75 1 (t75.readReg64 (.gpr 28) + t75.readReg64 (.gpr 1)) (sitePC initial.pc 76)
  let t77 := update t76 2 (8080) (sitePC initial.pc 77)
  let t78 := update t77 2 (t77.readReg64 (.gpr 28) + t77.readReg64 (.gpr 2)) (sitePC initial.pc 78)
  let t79 := update t78 3 (5472) (sitePC initial.pc 79)
  obtain ⟨r73,c74⟩ := cur.reg (j := 74) entry 0 (s.readReg64 (.gpr 28) + 136)
    (add_imm initial.pc s (.gpr 0) (.gpr 28) 136) rfl rfl
  obtain ⟨r74,c75⟩ := c74.reg (j := 75) entry 1 (13064)
    rfl rfl rfl
  obtain ⟨r75,c76⟩ := c75.reg (j := 76) entry 1 (t75.readReg64 (.gpr 28) + t75.readReg64 (.gpr 1))
    (Discv5.Action.ARM64.add_gpr initial.pc t75 (.gpr 1) (.gpr 28) (.gpr 1)) rfl rfl
  obtain ⟨r76,c77⟩ := c76.reg (j := 77) entry 2 (8080)
    rfl rfl rfl
  obtain ⟨r77,c78⟩ := c77.reg (j := 78) entry 2 (t77.readReg64 (.gpr 28) + t77.readReg64 (.gpr 2))
    (Discv5.Action.ARM64.add_gpr initial.pc t77 (.gpr 2) (.gpr 28) (.gpr 2)) rfl rfl
  obtain ⟨r78,c79⟩ := c78.reg (j := 79) entry 3 (5472)
    rfl rfl rfl
  obtain ⟨r79,c80⟩ := c79.reg (j := 80) entry 3 (t79.readReg64 (.gpr 28) + t79.readReg64 (.gpr 3))
    (Discv5.Action.ARM64.add_gpr initial.pc t79 (.gpr 3) (.gpr 28) (.gpr 3)) rfl rfl
  exact ⟨r73.append (r74.append (r75.append (r76.append (r77.append (r78.append (r79)))))),c80⟩

def putArgsTrace (base : Address) : List Access := [mark base 82, mark base 83, mark base 84, mark base 85, mark base 86, mark base 87, mark base 88]

def putArgsState (base : Address) (s : State) :=
  let t83 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 83)
  let t84 := update t83 1 (t83.readReg64 (.gpr 22)) (sitePC base 84)
  let t85 := update t84 2 (t84.readReg64 (.gpr 28) + 32) (sitePC base 85)
  let t86 := update t85 3 (13080) (sitePC base 86)
  let t87 := update t86 3 (t86.readReg64 (.gpr 28) + t86.readReg64 (.gpr 3)) (sitePC base 87)
  let t88 := update t87 4 (13064) (sitePC base 88)
  let t89 := update t88 4 (t88.readReg64 (.gpr 28) + t88.readReg64 (.gpr 4)) (sitePC base 89)
  t89

theorem putArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 82 s) :
    Replay initial.pc (continuation initial) s (putArgsTrace initial.pc) (putArgsState initial.pc s) ∧
      Cursor initial 89 (putArgsState initial.pc s) := by
  let t83 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 83)
  let t84 := update t83 1 (t83.readReg64 (.gpr 22)) (sitePC initial.pc 84)
  let t85 := update t84 2 (t84.readReg64 (.gpr 28) + 32) (sitePC initial.pc 85)
  let t86 := update t85 3 (13080) (sitePC initial.pc 86)
  let t87 := update t86 3 (t86.readReg64 (.gpr 28) + t86.readReg64 (.gpr 3)) (sitePC initial.pc 87)
  let t88 := update t87 4 (13064) (sitePC initial.pc 88)
  obtain ⟨r82,c83⟩ := cur.reg (j := 83) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r83,c84⟩ := c83.reg (j := 84) entry 1 (t83.readReg64 (.gpr 22))
    (move_gpr initial.pc t83 (.gpr 1) (.gpr 22)) rfl rfl
  obtain ⟨r84,c85⟩ := c84.reg (j := 85) entry 2 (t84.readReg64 (.gpr 28) + 32)
    (add_imm initial.pc t84 (.gpr 2) (.gpr 28) 32) rfl rfl
  obtain ⟨r85,c86⟩ := c85.reg (j := 86) entry 3 (13080)
    rfl rfl rfl
  obtain ⟨r86,c87⟩ := c86.reg (j := 87) entry 3 (t86.readReg64 (.gpr 28) + t86.readReg64 (.gpr 3))
    (Discv5.Action.ARM64.add_gpr initial.pc t86 (.gpr 3) (.gpr 28) (.gpr 3)) rfl rfl
  obtain ⟨r87,c88⟩ := c87.reg (j := 88) entry 4 (13064)
    rfl rfl rfl
  obtain ⟨r88,c89⟩ := c88.reg (j := 89) entry 4 (t88.readReg64 (.gpr 28) + t88.readReg64 (.gpr 4))
    (Discv5.Action.ARM64.add_gpr initial.pc t88 (.gpr 4) (.gpr 28) (.gpr 4)) rfl rfl
  exact ⟨r82.append (r83.append (r84.append (r85.append (r86.append (r87.append (r88)))))),c89⟩

def addArgsTrace (base : Address) : List Access := [mark base 92, mark base 93, mark base 94, mark base 95]

def addArgsState (base : Address) (s : State) :=
  let t93 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 93)
  let t94 := update t93 1 (2264) (sitePC base 94)
  let t95 := update t94 1 (t94.readReg64 (.gpr 28) + t94.readReg64 (.gpr 1)) (sitePC base 95)
  let t96 := update t95 2 (t95.readReg64 (.gpr 28) + 336) (sitePC base 96)
  t96

theorem addArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 92 s) :
    Replay initial.pc (continuation initial) s (addArgsTrace initial.pc) (addArgsState initial.pc s) ∧
      Cursor initial 96 (addArgsState initial.pc s) := by
  let t93 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 93)
  let t94 := update t93 1 (2264) (sitePC initial.pc 94)
  let t95 := update t94 1 (t94.readReg64 (.gpr 28) + t94.readReg64 (.gpr 1)) (sitePC initial.pc 95)
  obtain ⟨r92,c93⟩ := cur.reg (j := 93) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r93,c94⟩ := c93.reg (j := 94) entry 1 (2264)
    rfl rfl rfl
  obtain ⟨r94,c95⟩ := c94.reg (j := 95) entry 1 (t94.readReg64 (.gpr 28) + t94.readReg64 (.gpr 1))
    (Discv5.Action.ARM64.add_gpr initial.pc t94 (.gpr 1) (.gpr 28) (.gpr 1)) rfl rfl
  obtain ⟨r95,c96⟩ := c95.reg (j := 96) entry 2 (t95.readReg64 (.gpr 28) + 336)
    (add_imm initial.pc t95 (.gpr 2) (.gpr 28) 336) rfl rfl
  exact ⟨r92.append (r93.append (r94.append (r95))),c96⟩

def dispatchArgsTrace (base : Address) : List Access := [mark base 97]

def dispatchArgsState (base : Address) (s : State) :=
  let t98 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 98)
  t98

theorem dispatchArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 97 s) :
    Replay initial.pc (continuation initial) s (dispatchArgsTrace initial.pc) (dispatchArgsState initial.pc s) ∧
      Cursor initial 98 (dispatchArgsState initial.pc s) := by
  obtain ⟨r97,c98⟩ := cur.reg (j := 98) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  exact ⟨r97,c98⟩

end Discv5.OnHandshake.ARM64
