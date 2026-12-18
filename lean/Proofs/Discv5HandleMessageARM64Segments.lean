import Proofs.Discv5HandleMessageARM64Gates

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def plainTrace (base : Address) : List Access := [mark base 7,
  mark base 8,
  mark base 9]

def plainState (base : Address) (s : State) :=
  let t8 := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let t9 := update t8 19 (5472) (sitePC base 9)
  let t10 := update t9 19 (t9.readReg64 (.gpr 28) + t9.readReg64 (.gpr 19)) (sitePC base 10)
  t10

theorem plain_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (plainTrace initial.pc) (plainState initial.pc s) ∧
      Cursor initial 10 (plainState initial.pc s) := by
  let t8 := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  let t9 := update t8 19 (5472) (sitePC initial.pc 9)
  obtain ⟨r7,c8⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r8,c9⟩ := c8.reg (j := 9) entry 19 (5472)
    rfl rfl rfl
  obtain ⟨r9,c10⟩ := c9.reg (j := 10) entry 19 (t9.readReg64 (.gpr 28) + t9.readReg64 (.gpr 19))
    (Discv5.Action.ARM64.add_gpr initial.pc t9 (.gpr 19) (.gpr 28) (.gpr 19)) rfl rfl
  exact ⟨r7.append (r8.append (r9)),c10⟩

def countTrace (base addr : Address) : List Access := [⟨sitePC base 10,some (addr,8),none⟩]

def countState (base word : Address) (s : State) :=
  let t11 := update s 20 word (sitePC base 11)
  t11

theorem count_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s)
    (location : s.readReg64 (.gpr 19) + 16#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (countTrace initial.pc addr) (countState initial.pc word s) ∧
      Cursor initial 11 (countState initial.pc word s) := by
  obtain ⟨r10,c11⟩ := cur.load (j := 11) entry 20 19 16 addr word (by decide) location value rfl rfl grant
  exact ⟨r10,c11⟩

def payloadOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 13,some (addr,8),none⟩]

def payloadOffsetState (base word : Address) (s : State) :=
  let t14 := update s 9 word (sitePC base 14)
  t14

theorem payloadOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s)
    (location : s.readReg64 (.gpr 19) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (payloadOffsetTrace initial.pc addr) (payloadOffsetState initial.pc word s) ∧
      Cursor initial 14 (payloadOffsetState initial.pc word s) := by
  obtain ⟨r13,c14⟩ := cur.load (j := 14) entry 9 19 8 addr word (by decide) location value rfl rfl grant
  exact ⟨r13,c14⟩

def payloadBaseTrace (base : Address) : List Access := [mark base 14]

def payloadBaseState (base : Address) (s : State) :=
  let t15 := update s 19 (s.readReg64 (.gpr 19) + s.readReg64 (.gpr 9)) (sitePC base 15)
  t15

theorem payloadBase_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) :
    Replay initial.pc (continuation initial) s (payloadBaseTrace initial.pc) (payloadBaseState initial.pc s) ∧
      Cursor initial 15 (payloadBaseState initial.pc s) := by
  obtain ⟨r14,c15⟩ := cur.reg (j := 15) entry 19 (s.readReg64 (.gpr 19) + s.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 19) (.gpr 19) (.gpr 9)) rfl rfl
  exact ⟨r14,c15⟩

def messageTagTrace (base addr : Address) : List Access := [⟨sitePC base 15,some (addr,1),none⟩]

def messageTagState (base : Address) (word : BitVec 8) (s : State) :=
  let t16 := update s 22 (word.zeroExtend 64) (sitePC base 16)
  t16

theorem messageTag_run {initial s : State} {addr : Address} {word : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s)
    (location : s.readReg64 (.gpr 19) + 0#64 = addr)
    (value : s.mem.read8 addr = word)
    (grant : s.mem.canRead addr 1 = true) :
    Replay initial.pc (continuation initial) s (messageTagTrace initial.pc addr) (messageTagState initial.pc word s) ∧
      Cursor initial 16 (messageTagState initial.pc word s) := by
  obtain ⟨r15,c16⟩ := cur.load8 (j := 16) entry 22 19 0 addr word (by decide) location value rfl rfl grant
  exact ⟨r15,c16⟩

def bodyTrace (base : Address) : List Access := [mark base 16,
  mark base 17,
  mark base 18]

def bodyState (base : Address) (s : State) :=
  let t17 := update s 21 (9384) (sitePC base 17)
  let t18 := update t17 21 (t17.readReg64 (.gpr 28) + t17.readReg64 (.gpr 21)) (sitePC base 18)
  let t19 := update t18 9 (t18.readReg64 (.gpr 20) - 1) (sitePC base 19)
  t19

theorem body_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) :
    Replay initial.pc (continuation initial) s (bodyTrace initial.pc) (bodyState initial.pc s) ∧
      Cursor initial 19 (bodyState initial.pc s) := by
  let t17 := update s 21 (9384) (sitePC initial.pc 17)
  let t18 := update t17 21 (t17.readReg64 (.gpr 28) + t17.readReg64 (.gpr 21)) (sitePC initial.pc 18)
  obtain ⟨r16,c17⟩ := cur.reg (j := 17) entry 21 (9384)
    rfl rfl rfl
  obtain ⟨r17,c18⟩ := c17.reg (j := 18) entry 21 (t17.readReg64 (.gpr 28) + t17.readReg64 (.gpr 21))
    (Discv5.Action.ARM64.add_gpr initial.pc t17 (.gpr 21) (.gpr 28) (.gpr 21)) rfl rfl
  obtain ⟨r18,c19⟩ := c18.reg (j := 19) entry 9 (t18.readReg64 (.gpr 20) - 1)
    (Discv5.Action.ARM64.sub_imm initial.pc t18 (.gpr 9) (.gpr 20) 1) rfl rfl
  exact ⟨r16.append (r17.append (r18)),c19⟩

def bodyLengthTrace (base addr : Address) : List Access := [⟨sitePC base 19,none,some (addr,8)⟩]

def bodyLengthState (base addr word : Address) (s : State) :=
  let t20 := putWord s (sitePC base 20) addr word
  t20

theorem bodyLength_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s)
    (location : s.readReg64 (.gpr 21) + 16#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (bodyLengthTrace initial.pc addr) (bodyLengthState initial.pc addr word s) ∧
      Cursor initial 20 (bodyLengthState initial.pc addr word s) := by
  obtain ⟨r19,c20⟩ := cur.store (j := 20) entry (.gpr 9) 21 16 addr word location value rfl rfl grant sep
  exact ⟨r19,c20⟩

def capacityTrace (base : Address) : List Access := [mark base 20]

def capacityState (base : Address) (s : State) :=
  let t21 := update s 17 (1304) (sitePC base 21)
  t21

theorem capacity_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) :
    Replay initial.pc (continuation initial) s (capacityTrace initial.pc) (capacityState initial.pc s) ∧
      Cursor initial 21 (capacityState initial.pc s) := by
  obtain ⟨r20,c21⟩ := cur.reg (j := 21) entry 17 (1304)
    rfl rfl rfl
  exact ⟨r20,c21⟩

def bodyCapacityTrace (base addr : Address) : List Access := [⟨sitePC base 21,none,some (addr,8)⟩]

def bodyCapacityState (base addr word : Address) (s : State) :=
  let t22 := putWord s (sitePC base 22) addr word
  t22

theorem bodyCapacity_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s)
    (location : s.readReg64 (.gpr 21) + 0#64 = addr)
    (value : s.readReg64 (.gpr 17) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (bodyCapacityTrace initial.pc addr) (bodyCapacityState initial.pc addr word s) ∧
      Cursor initial 22 (bodyCapacityState initial.pc addr word s) := by
  obtain ⟨r21,c22⟩ := cur.store (j := 22) entry (.gpr 17) 21 0 addr word location value rfl rfl grant sep
  exact ⟨r21,c22⟩

def offsetValueTrace (base : Address) : List Access := [mark base 22]

def offsetValueState (base : Address) (s : State) :=
  let t23 := update s 17 (24) (sitePC base 23)
  t23

theorem offsetValue_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) :
    Replay initial.pc (continuation initial) s (offsetValueTrace initial.pc) (offsetValueState initial.pc s) ∧
      Cursor initial 23 (offsetValueState initial.pc s) := by
  obtain ⟨r22,c23⟩ := cur.reg (j := 23) entry 17 (24)
    rfl rfl rfl
  exact ⟨r22,c23⟩

def bodyOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 23,none,some (addr,8)⟩]

def bodyOffsetState (base addr word : Address) (s : State) :=
  let t24 := putWord s (sitePC base 24) addr word
  t24

theorem bodyOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s)
    (location : s.readReg64 (.gpr 21) + 8#64 = addr)
    (value : s.readReg64 (.gpr 17) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (bodyOffsetTrace initial.pc addr) (bodyOffsetState initial.pc addr word s) ∧
      Cursor initial 24 (bodyOffsetState initial.pc addr word s) := by
  obtain ⟨r23,c24⟩ := cur.store (j := 24) entry (.gpr 17) 21 8 addr word location value rfl rfl grant sep
  exact ⟨r23,c24⟩

def copyBodyArgsTrace (base : Address) : List Access := [mark base 24,
  mark base 25,
  mark base 26]

def copyBodyArgsState (base : Address) (s : State) :=
  let t25 := update s 0 (s.readReg64 (.gpr 21) + 24) (sitePC base 25)
  let t26 := update t25 1 (t25.readReg64 (.gpr 19) + 1) (sitePC base 26)
  let t27 := update t26 2 (t26.readReg64 (.gpr 20) - 1) (sitePC base 27)
  t27

theorem copyBodyArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s (copyBodyArgsTrace initial.pc) (copyBodyArgsState initial.pc s) ∧
      Cursor initial 27 (copyBodyArgsState initial.pc s) := by
  let t25 := update s 0 (s.readReg64 (.gpr 21) + 24) (sitePC initial.pc 25)
  let t26 := update t25 1 (t25.readReg64 (.gpr 19) + 1) (sitePC initial.pc 26)
  obtain ⟨r24,c25⟩ := cur.reg (j := 25) entry 0 (s.readReg64 (.gpr 21) + 24)
    (add_imm initial.pc s (.gpr 0) (.gpr 21) 24) rfl rfl
  obtain ⟨r25,c26⟩ := c25.reg (j := 26) entry 1 (t25.readReg64 (.gpr 19) + 1)
    (add_imm initial.pc t25 (.gpr 1) (.gpr 19) 1) rfl rfl
  obtain ⟨r26,c27⟩ := c26.reg (j := 27) entry 2 (t26.readReg64 (.gpr 20) - 1)
    (Discv5.Action.ARM64.sub_imm initial.pc t26 (.gpr 2) (.gpr 20) 1) rfl rfl
  exact ⟨r24.append (r25.append (r26)),c27⟩

def itemsTrace (base : Address) : List Access := [mark base 28,
  mark base 29,
  mark base 30]

def itemsState (base : Address) (s : State) :=
  let t29 := update s 1 (23776) (sitePC base 29)
  let t30 := update t29 1 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 1)) (sitePC base 30)
  let t31 := update t30 9 (40984) (sitePC base 31)
  t31

theorem items_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s (itemsTrace initial.pc) (itemsState initial.pc s) ∧
      Cursor initial 31 (itemsState initial.pc s) := by
  let t29 := update s 1 (23776) (sitePC initial.pc 29)
  let t30 := update t29 1 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 1)) (sitePC initial.pc 30)
  obtain ⟨r28,c29⟩ := cur.reg (j := 29) entry 1 (23776)
    rfl rfl rfl
  obtain ⟨r29,c30⟩ := c29.reg (j := 30) entry 1 (t29.readReg64 (.gpr 28) + t29.readReg64 (.gpr 1))
    (Discv5.Action.ARM64.add_gpr initial.pc t29 (.gpr 1) (.gpr 28) (.gpr 1)) rfl rfl
  obtain ⟨r30,c31⟩ := c30.reg (j := 31) entry 9 (40984)
    rfl rfl rfl
  exact ⟨r28.append (r29.append (r30)),c31⟩

def itemsCapacityTrace (base addr : Address) : List Access := [⟨sitePC base 31,none,some (addr,8)⟩]

def itemsCapacityState (base addr word : Address) (s : State) :=
  let t32 := putWord s (sitePC base 32) addr word
  t32

theorem itemsCapacity_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s)
    (location : s.readReg64 (.gpr 1) + 0#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (itemsCapacityTrace initial.pc addr) (itemsCapacityState initial.pc addr word s) ∧
      Cursor initial 32 (itemsCapacityState initial.pc addr word s) := by
  obtain ⟨r31,c32⟩ := cur.store (j := 32) entry (.gpr 9) 1 0 addr word location value rfl rfl grant sep
  exact ⟨r31,c32⟩

def decodeArgsTrace (base : Address) : List Access := [mark base 32]

def decodeArgsState (base : Address) (s : State) :=
  let t33 := update s 0 (s.readReg64 (.gpr 21)) (sitePC base 33)
  t33

theorem decodeArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s) :
    Replay initial.pc (continuation initial) s (decodeArgsTrace initial.pc) (decodeArgsState initial.pc s) ∧
      Cursor initial 33 (decodeArgsState initial.pc s) := by
  obtain ⟨r32,c33⟩ := cur.reg (j := 33) entry 0 (s.readReg64 (.gpr 21))
    (move_gpr initial.pc s (.gpr 0) (.gpr 21)) rfl rfl
  exact ⟨r32,c33⟩

def tableBaseTrace (base : Address) : List Access := [mark base 35,
  mark base 36]

def tableBaseState (base : Address) (s : State) :=
  let t36 := update s 9 (23776) (sitePC base 36)
  let t37 := update t36 9 (t36.readReg64 (.gpr 28) + t36.readReg64 (.gpr 9)) (sitePC base 37)
  t37

theorem tableBase_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) :
    Replay initial.pc (continuation initial) s (tableBaseTrace initial.pc) (tableBaseState initial.pc s) ∧
      Cursor initial 37 (tableBaseState initial.pc s) := by
  let t36 := update s 9 (23776) (sitePC initial.pc 36)
  obtain ⟨r35,c36⟩ := cur.reg (j := 36) entry 9 (23776)
    rfl rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 9 (t36.readReg64 (.gpr 28) + t36.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t36 (.gpr 9) (.gpr 28) (.gpr 9)) rfl rfl
  exact ⟨r35.append (r36),c37⟩

def rootOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 37,some (addr,8),none⟩]

def rootOffsetState (base word : Address) (s : State) :=
  let t38 := update s 10 word (sitePC base 38)
  t38

theorem rootOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s)
    (location : s.readReg64 (.gpr 9) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (rootOffsetTrace initial.pc addr) (rootOffsetState initial.pc word s) ∧
      Cursor initial 38 (rootOffsetState initial.pc word s) := by
  obtain ⟨r37,c38⟩ := cur.load (j := 38) entry 10 9 8 addr word (by decide) location value rfl rfl grant
  exact ⟨r37,c38⟩

def rootBaseTrace (base : Address) : List Access := [mark base 38]

def rootBaseState (base : Address) (s : State) :=
  let t39 := update s 9 (s.readReg64 (.gpr 9) + s.readReg64 (.gpr 10)) (sitePC base 39)
  t39

theorem rootBase_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) :
    Replay initial.pc (continuation initial) s (rootBaseTrace initial.pc) (rootBaseState initial.pc s) ∧
      Cursor initial 39 (rootBaseState initial.pc s) := by
  obtain ⟨r38,c39⟩ := cur.reg (j := 39) entry 9 (s.readReg64 (.gpr 9) + s.readReg64 (.gpr 10))
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 9) (.gpr 9) (.gpr 10)) rfl rfl
  exact ⟨r38,c39⟩

def rootKindTrace (base addr : Address) : List Access := [⟨sitePC base 39,some (addr,8),none⟩]

def rootKindState (base word : Address) (s : State) :=
  let t40 := update s 10 word (sitePC base 40)
  t40

theorem rootKind_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s)
    (location : s.readReg64 (.gpr 9) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (rootKindTrace initial.pc addr) (rootKindState initial.pc word s) ∧
      Cursor initial 40 (rootKindState initial.pc word s) := by
  obtain ⟨r39,c40⟩ := cur.load (j := 40) entry 10 9 0 addr word (by decide) location value rfl rfl grant
  exact ⟨r39,c40⟩

def fieldArgsTrace (base : Address) : List Access := [mark base 42,
  mark base 43]

def fieldArgsState (base : Address) (s : State) :=
  let t43 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 43)
  let t44 := update t43 1 (0) (sitePC base 44)
  t44

theorem fieldArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) :
    Replay initial.pc (continuation initial) s (fieldArgsTrace initial.pc) (fieldArgsState initial.pc s) ∧
      Cursor initial 44 (fieldArgsState initial.pc s) := by
  let t43 := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 43)
  obtain ⟨r42,c43⟩ := cur.reg (j := 43) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r43,c44⟩ := c43.reg (j := 44) entry 1 (0)
    rfl rfl rfl
  exact ⟨r42.append (r43),c44⟩

def idBaseTrace (base : Address) : List Access := [mark base 46]

def idBaseState (base : Address) (s : State) :=
  let t47 := update s 23 (s.readReg64 (.gpr 0)) (sitePC base 47)
  t47

theorem idBase_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) :
    Replay initial.pc (continuation initial) s (idBaseTrace initial.pc) (idBaseState initial.pc s) ∧
      Cursor initial 47 (idBaseState initial.pc s) := by
  obtain ⟨r46,c47⟩ := cur.reg (j := 47) entry 23 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 23) (.gpr 0)) rfl rfl
  exact ⟨r46,c47⟩

def idKindTrace (base addr : Address) : List Access := [⟨sitePC base 47,some (addr,8),none⟩]

def idKindState (base word : Address) (s : State) :=
  let t48 := update s 9 word (sitePC base 48)
  t48

theorem idKind_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s)
    (location : s.readReg64 (.gpr 23) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (idKindTrace initial.pc addr) (idKindState initial.pc word s) ∧
      Cursor initial 48 (idKindState initial.pc word s) := by
  obtain ⟨r47,c48⟩ := cur.load (j := 48) entry 9 23 0 addr word (by decide) location value rfl rfl grant
  exact ⟨r47,c48⟩

def idLengthTrace (base addr : Address) : List Access := [⟨sitePC base 50,some (addr,8),none⟩]

def idLengthState (base word : Address) (s : State) :=
  let t51 := update s 20 word (sitePC base 51)
  t51

theorem idLength_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s)
    (location : s.readReg64 (.gpr 23) + 16#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (idLengthTrace initial.pc addr) (idLengthState initial.pc word s) ∧
      Cursor initial 51 (idLengthState initial.pc word s) := by
  obtain ⟨r50,c51⟩ := cur.load (j := 51) entry 20 23 16 addr word (by decide) location value rfl rfl grant
  exact ⟨r50,c51⟩

def setLengthTrace (base addr : Address) : List Access := [⟨sitePC base 53,none,some (addr,8)⟩]

def setLengthState (base addr word : Address) (s : State) :=
  let t54 := putWord s (sitePC base 54) addr word
  t54

theorem setLength_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s)
    (location : s.readReg64 (.gpr 28) + 72#64 = addr)
    (value : s.readReg64 (.gpr 20) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (setLengthTrace initial.pc addr) (setLengthState initial.pc addr word s) ∧
      Cursor initial 54 (setLengthState initial.pc addr word s) := by
  obtain ⟨r53,c54⟩ := cur.store (j := 54) entry (.gpr 20) 28 72 addr word location value rfl rfl grant sep
  exact ⟨r53,c54⟩

def clearIdTrace (base addr : Address) : List Access := [⟨sitePC base 54,none,some (addr,8)⟩]

def clearIdState (base addr word : Address) (s : State) :=
  let t55 := putWord s (sitePC base 55) addr word
  t55

theorem clearId_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 54 s)
    (location : s.readReg64 (.gpr 28) + 64#64 = addr)
    (value : s.readReg64 .xzr = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (clearIdTrace initial.pc addr) (clearIdState initial.pc addr word s) ∧
      Cursor initial 55 (clearIdState initial.pc addr word s) := by
  obtain ⟨r54,c55⟩ := cur.store (j := 55) entry .xzr 28 64 addr word location value rfl rfl grant sep
  exact ⟨r54,c55⟩

def idDestTrace (base : Address) : List Access := [mark base 55]

def idDestState (base : Address) (s : State) :=
  let t56 := update s 0 (s.readReg64 (.gpr 28) + 64) (sitePC base 56)
  t56

theorem idDest_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s) :
    Replay initial.pc (continuation initial) s (idDestTrace initial.pc) (idDestState initial.pc s) ∧
      Cursor initial 56 (idDestState initial.pc s) := by
  obtain ⟨r55,c56⟩ := cur.reg (j := 56) entry 0 (s.readReg64 (.gpr 28) + 64)
    (add_imm initial.pc s (.gpr 0) (.gpr 28) 64) rfl rfl
  exact ⟨r55,c56⟩

def idOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 56,some (addr,8),none⟩]

def idOffsetState (base word : Address) (s : State) :=
  let t57 := update s 1 word (sitePC base 57)
  t57

theorem idOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s)
    (location : s.readReg64 (.gpr 23) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (idOffsetTrace initial.pc addr) (idOffsetState initial.pc word s) ∧
      Cursor initial 57 (idOffsetState initial.pc word s) := by
  obtain ⟨r56,c57⟩ := cur.load (j := 57) entry 1 23 8 addr word (by decide) location value rfl rfl grant
  exact ⟨r56,c57⟩

def copyIdArgsTrace (base : Address) : List Access := [mark base 57,
  mark base 58,
  mark base 59,
  mark base 60]

def copyIdArgsState (base : Address) (s : State) :=
  let t58 := update s 17 (9408) (sitePC base 58)
  let t59 := update t58 1 (t58.readReg64 (.gpr 1) + t58.readReg64 (.gpr 17)) (sitePC base 59)
  let t60 := update t59 1 (t59.readReg64 (.gpr 1) + t59.readReg64 (.gpr 28)) (sitePC base 60)
  let t61 := update t60 2 (t60.readReg64 (.gpr 20)) (sitePC base 61)
  t61

theorem copyIdArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s) :
    Replay initial.pc (continuation initial) s (copyIdArgsTrace initial.pc) (copyIdArgsState initial.pc s) ∧
      Cursor initial 61 (copyIdArgsState initial.pc s) := by
  let t58 := update s 17 (9408) (sitePC initial.pc 58)
  let t59 := update t58 1 (t58.readReg64 (.gpr 1) + t58.readReg64 (.gpr 17)) (sitePC initial.pc 59)
  let t60 := update t59 1 (t59.readReg64 (.gpr 1) + t59.readReg64 (.gpr 28)) (sitePC initial.pc 60)
  obtain ⟨r57,c58⟩ := cur.reg (j := 58) entry 17 (9408)
    rfl rfl rfl
  obtain ⟨r58,c59⟩ := c58.reg (j := 59) entry 1 (t58.readReg64 (.gpr 1) + t58.readReg64 (.gpr 17))
    (Discv5.Action.ARM64.add_gpr initial.pc t58 (.gpr 1) (.gpr 1) (.gpr 17)) rfl rfl
  obtain ⟨r59,c60⟩ := c59.reg (j := 60) entry 1 (t59.readReg64 (.gpr 1) + t59.readReg64 (.gpr 28))
    (Discv5.Action.ARM64.add_gpr initial.pc t59 (.gpr 1) (.gpr 1) (.gpr 28)) rfl rfl
  obtain ⟨r60,c61⟩ := c60.reg (j := 61) entry 2 (t60.readReg64 (.gpr 20))
    (move_gpr initial.pc t60 (.gpr 2) (.gpr 20)) rfl rfl
  exact ⟨r57.append (r58.append (r59.append (r60))),c61⟩

def handlerArgsTrace (base : Address) : List Access := [mark base 62]

def handlerArgsState (base : Address) (s : State) :=
  let t63 := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 63)
  t63

theorem handlerArgs_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) :
    Replay initial.pc (continuation initial) s (handlerArgsTrace initial.pc) (handlerArgsState initial.pc s) ∧
      Cursor initial 63 (handlerArgsState initial.pc s) := by
  obtain ⟨r62,c63⟩ := cur.reg (j := 63) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  exact ⟨r62,c63⟩

end Discv5.HandleMessage.ARM64
