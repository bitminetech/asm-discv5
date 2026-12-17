import Proofs.Discv5OnFindNodeARM64Arithmetic
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readKindTrace (base addr : Address) : List Access := [mark base 11,
  ⟨sitePC base 12,some (addr,8),none⟩]

def readKindState (base word : Address) (s : State) :=
  let t12 := update s 19 (s.readReg64 (.gpr 0)) (sitePC base 12)
  let t13 := update t12 9 word (sitePC base 13)
  t13

theorem readKind_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 11 s)
    (location : s.readReg64 (.gpr 0) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readKindTrace initial.pc addr) (readKindState initial.pc word s) ∧
      Cursor initial 13 (readKindState initial.pc word s) := by
  let t12 := update s 19 (s.readReg64 (.gpr 0)) (sitePC initial.pc 12)
  obtain ⟨r11,c12⟩ := cur.reg (j := 12) entry 19 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 19) (.gpr 0)) rfl rfl
  obtain ⟨r12,c13⟩ := c12.load (j := 13) entry 9 19 0 addr word  (by decide) location value rfl rfl grant
  exact ⟨r11.append (r12),c13⟩

def listOriginTrace (base addr : Address) : List Access := [mark base 15,
  mark base 16,
  ⟨sitePC base 17,some (addr,8),none⟩,
  mark base 18]

def listOriginState (base word : Address) (s : State) :=
  let t16 := update s 27 (23776) (sitePC base 16)
  let t17 := update t16 27 (t16.readReg64 (.gpr 28) + t16.readReg64 (.gpr 27)) (sitePC base 17)
  let t18 := update t17 10 word (sitePC base 18)
  let t19 := update t18 27 (t18.readReg64 (.gpr 27) + t18.readReg64 (.gpr 10)) (sitePC base 19)
  t19

theorem listOrigin_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s)
    (location : (s.readReg64 (.gpr 28) + 23776#64) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (listOriginTrace initial.pc addr) (listOriginState initial.pc word s) ∧
      Cursor initial 19 (listOriginState initial.pc word s) := by
  let t16 := update s 27 (23776) (sitePC initial.pc 16)
  let t17 := update t16 27 (t16.readReg64 (.gpr 28) + t16.readReg64 (.gpr 27)) (sitePC initial.pc 17)
  let t18 := update t17 10 word (sitePC initial.pc 18)
  obtain ⟨r15,c16⟩ := cur.reg (j := 16) entry 27 (23776)
    (rfl) rfl rfl
  obtain ⟨r16,c17⟩ := c16.reg (j := 17) entry 27 (t16.readReg64 (.gpr 28) + t16.readReg64 (.gpr 27))
    (Discv5.Action.ARM64.add_gpr initial.pc t16 (.gpr 27) (.gpr 28) (.gpr 27)) rfl rfl
  obtain ⟨r17,c18⟩ := c17.load (j := 18) entry 10 27 8 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r18,c19⟩ := c18.reg (j := 19) entry 27 (t18.readReg64 (.gpr 27) + t18.readReg64 (.gpr 10))
    (Discv5.Action.ARM64.add_gpr initial.pc t18 (.gpr 27) (.gpr 27) (.gpr 10)) rfl rfl
  exact ⟨r15.append (r16.append (r17.append (r18))),c19⟩

def listBoundsTrace (base addr : Address) : List Access := [mark base 19,
  mark base 20,
  ⟨sitePC base 21,some (addr,8),none⟩,
  mark base 22,
  mark base 23,
  mark base 24]

def listBoundsState (base word : Address) (s : State) :=
  let t20 := update s 20 (s.readReg64 (.gpr 19) - s.readReg64 (.gpr 27)) (sitePC base 20)
  let t21 := update t20 20 (t20.readReg64 (.gpr 20) >>> 5) (sitePC base 21)
  let t22 := update t21 21 word (sitePC base 22)
  let t23 := update t22 21 (t22.readReg64 (.gpr 20) + t22.readReg64 (.gpr 21)) (sitePC base 23)
  let t24 := update t23 20 (t23.readReg64 (.gpr 20) + 1) (sitePC base 24)
  let t25 := update t24 22 (0) (sitePC base 25)
  t25

theorem listBounds_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s)
    (location : s.readReg64 (.gpr 19) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (listBoundsTrace initial.pc addr) (listBoundsState initial.pc word s) ∧
      Cursor initial 25 (listBoundsState initial.pc word s) := by
  let t20 := update s 20 (s.readReg64 (.gpr 19) - s.readReg64 (.gpr 27)) (sitePC initial.pc 20)
  let t21 := update t20 20 (t20.readReg64 (.gpr 20) >>> 5) (sitePC initial.pc 21)
  let t22 := update t21 21 word (sitePC initial.pc 22)
  let t23 := update t22 21 (t22.readReg64 (.gpr 20) + t22.readReg64 (.gpr 21)) (sitePC initial.pc 23)
  let t24 := update t23 20 (t23.readReg64 (.gpr 20) + 1) (sitePC initial.pc 24)
  obtain ⟨r19,c20⟩ := cur.reg (j := 20) entry 20 (s.readReg64 (.gpr 19) - s.readReg64 (.gpr 27))
    (Discv5.Action.ARM64.sub_gpr initial.pc s (.gpr 20) (.gpr 19) (.gpr 27)) rfl rfl
  obtain ⟨r20,c21⟩ := c20.reg (j := 21) entry 20 (t20.readReg64 (.gpr 20) >>> 5)
    (read_index initial.pc t20) rfl rfl
  obtain ⟨r21,c22⟩ := c21.load (j := 22) entry 21 19 24 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r22,c23⟩ := c22.reg (j := 23) entry 21 (t22.readReg64 (.gpr 20) + t22.readReg64 (.gpr 21))
    (Discv5.Action.ARM64.add_gpr initial.pc t22 (.gpr 21) (.gpr 20) (.gpr 21)) rfl rfl
  obtain ⟨r23,c24⟩ := c23.reg (j := 24) entry 20 (t23.readReg64 (.gpr 20) + 1)
    (add_imm initial.pc t23 (.gpr 20) (.gpr 20) 1) rfl rfl
  obtain ⟨r24,c25⟩ := c24.reg (j := 25) entry 22 (0)
    (rfl) rfl rfl
  exact ⟨r19.append (r20.append (r21.append (r22.append (r23.append (r24))))),c25⟩

def itemAddressTrace (base addr : Address) : List Access := [mark base 27,
  ⟨sitePC base 28,some (addr,8),none⟩,
  mark base 29]

def itemAddressState (base word : Address) (s : State) :=
  let t28 := update s 1 (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC base 28)
  let t29 := update t28 9 word (sitePC base 29)
  let t30 := update t29 20 (t29.readReg64 (.gpr 20) + t29.readReg64 (.gpr 9)) (sitePC base 30)
  t30

theorem itemAddress_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s)
    (location : (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5)) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (itemAddressTrace initial.pc addr) (itemAddressState initial.pc word s) ∧
      Cursor initial 30 (itemAddressState initial.pc word s) := by
  let t28 := update s 1 (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC initial.pc 28)
  let t29 := update t28 9 word (sitePC initial.pc 29)
  obtain ⟨r27,c28⟩ := cur.reg (j := 28) entry 1 (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5))
    (child_pointer initial.pc s) rfl rfl
  obtain ⟨r28,c29⟩ := c28.load (j := 29) entry 9 1 24 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r29,c30⟩ := c29.reg (j := 30) entry 20 (t29.readReg64 (.gpr 20) + t29.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t29 (.gpr 20) (.gpr 20) (.gpr 9)) rfl rfl
  exact ⟨r27.append (r28.append (r29)),c30⟩

def takeValueTrace (base : Address) : List Access := [mark base 33]

def takeValueState (base : Address) (s : State) :=
  let t34 := update s 24 (s.readReg64 (.gpr 0)) (sitePC base 34)
  t34

theorem takeValue_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s (takeValueTrace initial.pc) (takeValueState initial.pc s) ∧
      Cursor initial 34 (takeValueState initial.pc s) := by
  obtain ⟨r33,c34⟩ := cur.reg (j := 34) entry 24 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 24) (.gpr 0)) rfl rfl
  exact ⟨r33,c34⟩

end Discv5.OnFindNode.ARM64
