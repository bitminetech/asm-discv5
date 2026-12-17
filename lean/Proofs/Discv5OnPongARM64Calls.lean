import Proofs.Discv5OnPongARM64Jumps

namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def msg_fieldCall (base : Address) (s : State) :=
  let t := update s 1 1 (sitePC base 12)
  (t.writeReg64 .lr (sitePC base 13)).setPC (childPC base .msg_field)

def msg_fieldEvents (base : Address) : List Access :=
  [mark base 11,mark base 12]

theorem msg_field_call (entry : SaveEntry initial) (cur : Cursor initial 11 s) :
    Replay initial.pc (continuation initial) s (msg_fieldEvents initial.pc) (msg_fieldCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 12) entry 1 1
    rfl rfl rfl
  have jump := msg_field_jump entry c1
  exact r0.append (jump)

def item_uintCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC base 14)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 15)
  (u.writeReg64 .lr (sitePC base 16)).setPC (childPC base .item_uint)

def item_uintEvents (base : Address) : List Access :=
  [mark base 13,mark base 14,mark base 15]

theorem item_uint_call (entry : SaveEntry initial) (cur : Cursor initial 13 s) :
    Replay initial.pc (continuation initial) s (item_uintEvents initial.pc) (item_uintCall initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC initial.pc 14)
  obtain ⟨r0,c1⟩ := cur.reg (j := 14) entry 1 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 15) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  have jump := item_uint_jump entry c2
  exact r0.append (r1.append (jump))

def load_beCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28) + 64#64) (sitePC base 19)
  let u := update t 1 8 (sitePC base 20)
  (u.writeReg64 .lr (sitePC base 21)).setPC (childPC base .load_be)

def load_beEvents (base : Address) : List Access :=
  [mark base 18,mark base 19,mark base 20]

theorem load_be_call (entry : SaveEntry initial) (cur : Cursor initial 18 s) :
    Replay initial.pc (continuation initial) s (load_beEvents initial.pc) (load_beCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28) + 64#64) (sitePC initial.pc 19)
  obtain ⟨r0,c1⟩ := cur.reg (j := 19) entry 0 (s.readReg64 (.gpr 28) + 64#64)
    (add_imm initial.pc s (.gpr 0) (.gpr 28) 64) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 20) entry 1 8
    rfl rfl rfl
  have jump := load_be_jump entry c2
  exact r0.append (r1.append (jump))

def request_matchCall (base : Address) (s : State) :=
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC base 22)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 23)
  let v := update u 1 (u.readReg64 (.gpr 28) + 176#64) (sitePC base 24)
  let w := update v 3 1 (sitePC base 25)
  (w.writeReg64 .lr (sitePC base 26)).setPC (childPC base .request_match)

def request_matchEvents (base : Address) : List Access :=
  [mark base 21,mark base 22,mark base 23,mark base 24,mark base 25]

theorem request_match_call (entry : SaveEntry initial) (cur : Cursor initial 21 s) :
    Replay initial.pc (continuation initial) s (request_matchEvents initial.pc) (request_matchCall initial.pc s) := by
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC initial.pc 22)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC initial.pc 23)
  let v := update u 1 (u.readReg64 (.gpr 28) + 176#64) (sitePC initial.pc 24)
  obtain ⟨r0,c1⟩ := cur.reg (j := 22) entry 2 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 2) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 23) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 24) entry 1 (u.readReg64 (.gpr 28) + 176#64)
    (add_imm initial.pc u (.gpr 1) (.gpr 28) 176) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 25) entry 3 1
    rfl rfl rfl
  have jump := request_match_jump entry c4
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def msg_field_4Call (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 29)
  let u := update t 1 2 (sitePC base 30)
  (u.writeReg64 .lr (sitePC base 31)).setPC (childPC base .msg_field)

def msg_field_4Events (base : Address) : List Access :=
  [mark base 28,mark base 29,mark base 30]

theorem msg_field_4_call (entry : SaveEntry initial) (cur : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s (msg_field_4Events initial.pc) (msg_field_4Call initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 29)
  obtain ⟨r0,c1⟩ := cur.reg (j := 29) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 30) entry 1 2
    rfl rfl rfl
  have jump := msg_field_jump_4 entry c2
  exact r0.append (r1.append (jump))

def msg_field_5Call (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 42)
  let u := update t 1 3 (sitePC base 43)
  (u.writeReg64 .lr (sitePC base 44)).setPC (childPC base .msg_field)

def msg_field_5Events (base : Address) : List Access :=
  [mark base 41,mark base 42,mark base 43]

theorem msg_field_5_call (entry : SaveEntry initial) (cur : Cursor initial 41 s) :
    Replay initial.pc (continuation initial) s (msg_field_5Events initial.pc) (msg_field_5Call initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 42)
  obtain ⟨r0,c1⟩ := cur.reg (j := 42) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 43) entry 1 3
    rfl rfl rfl
  have jump := msg_field_jump_5 entry c2
  exact r0.append (r1.append (jump))

def item_uint_6Call (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC base 45)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 46)
  (u.writeReg64 .lr (sitePC base 47)).setPC (childPC base .item_uint)

def item_uint_6Events (base : Address) : List Access :=
  [mark base 44,mark base 45,mark base 46]

theorem item_uint_6_call (entry : SaveEntry initial) (cur : Cursor initial 44 s) :
    Replay initial.pc (continuation initial) s (item_uint_6Events initial.pc) (item_uint_6Call initial.pc s) := by
  let t := update s 1 (s.readReg64 (.gpr 0)) (sitePC initial.pc 45)
  obtain ⟨r0,c1⟩ := cur.reg (j := 45) entry 1 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 1) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 46) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  have jump := item_uint_jump_6 entry c2
  exact r0.append (r1.append (jump))

def actionCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 52)
  let u := update t 1 4 (sitePC base 53)
  let v := update u 2 80 (sitePC base 54)
  (v.writeReg64 .lr (sitePC base 55)).setPC (childPC base .action)

def actionEvents (base : Address) : List Access :=
  [mark base 51,mark base 52,mark base 53,mark base 54]

theorem action_call (entry : SaveEntry initial) (cur : Cursor initial 51 s) :
    Replay initial.pc (continuation initial) s (actionEvents initial.pc) (actionCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 52)
  let u := update t 1 4 (sitePC initial.pc 53)
  obtain ⟨r0,c1⟩ := cur.reg (j := 52) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 53) entry 1 4
    rfl rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 54) entry 2 80
    rfl rfl rfl
  have jump := action_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

def copyCall (base : Address) (s : State) :=
  let t := update s 2 (s.readReg64 (.gpr 24)) (sitePC base 69)
  (t.writeReg64 .lr (sitePC base 70)).setPC (childPC base .copy)

def copyEvents (base : Address) : List Access :=
  [mark base 68,mark base 69]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 68 s) :
    Replay initial.pc (continuation initial) s (copyEvents initial.pc) (copyCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 69) entry 2 (s.readReg64 (.gpr 24))
    (move_gpr initial.pc s (.gpr 2) (.gpr 24)) rfl rfl
  have jump := copy_jump entry c1
  exact r0.append (jump)

def copy_9Call (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 22) + 48#64) (sitePC base 71)
  let u := update t 1 (t.readReg64 (.gpr 28) + 176#64) (sitePC base 72)
  let v := update u 2 32 (sitePC base 73)
  (v.writeReg64 .lr (sitePC base 74)).setPC (childPC base .copy)

def copy_9Events (base : Address) : List Access :=
  [mark base 70,mark base 71,mark base 72,mark base 73]

theorem copy_9_call (entry : SaveEntry initial) (cur : Cursor initial 70 s) :
    Replay initial.pc (continuation initial) s (copy_9Events initial.pc) (copy_9Call initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 22) + 48#64) (sitePC initial.pc 71)
  let u := update t 1 (t.readReg64 (.gpr 28) + 176#64) (sitePC initial.pc 72)
  obtain ⟨r0,c1⟩ := cur.reg (j := 71) entry 0 (s.readReg64 (.gpr 22) + 48#64)
    (add_imm initial.pc s (.gpr 0) (.gpr 22) 48) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 72) entry 1 (t.readReg64 (.gpr 28) + 176#64)
    (add_imm initial.pc t (.gpr 1) (.gpr 28) 176) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 73) entry 2 32
    rfl rfl rfl
  have jump := copy_jump_9 entry c3
  exact r0.append (r1.append (r2.append (jump)))

def request_endCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 75)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 76)
  let v := update u 2 1 (sitePC base 77)
  (v.writeReg64 .lr (sitePC base 78)).setPC (childPC base .request_end)

def request_endEvents (base : Address) : List Access :=
  [mark base 74,mark base 75,mark base 76,mark base 77]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 74 s) :
    Replay initial.pc (continuation initial) s (request_endEvents initial.pc) (request_endCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 75)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 76)
  obtain ⟨r0,c1⟩ := cur.reg (j := 75) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 76) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 77) entry 2 1
    rfl rfl rfl
  have jump := request_end_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

def node_findCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 79)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 80)
  (u.writeReg64 .lr (sitePC base 81)).setPC (childPC base .node_find)

def node_findEvents (base : Address) : List Access :=
  [mark base 78,mark base 79,mark base 80]

theorem node_find_call (entry : SaveEntry initial) (cur : Cursor initial 78 s) :
    Replay initial.pc (continuation initial) s (node_findEvents initial.pc) (node_findCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 79)
  obtain ⟨r0,c1⟩ := cur.reg (j := 79) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 80) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  have jump := node_find_jump entry c2
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 87)
  let u := update t 1 (t.readReg64 (.gpr 21)) (sitePC base 88)
  let v := update u 2 771 (sitePC base 89)
  let w := update v 3 1 (sitePC base 90)
  let y := update w 4 0 (sitePC base 91)
  (y.writeReg64 .lr (sitePC base 92)).setPC (childPC base .request_start)

def request_startEvents (base : Address) : List Access :=
  [mark base 86,mark base 87,mark base 88,mark base 89,mark base 90,mark base 91]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 86 s) :
    Replay initial.pc (continuation initial) s (request_startEvents initial.pc) (request_startCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 87)
  let u := update t 1 (t.readReg64 (.gpr 21)) (sitePC initial.pc 88)
  let v := update u 2 771 (sitePC initial.pc 89)
  let w := update v 3 1 (sitePC initial.pc 90)
  obtain ⟨r0,c1⟩ := cur.reg (j := 87) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 88) entry 1 (t.readReg64 (.gpr 21))
    (move_gpr initial.pc t (.gpr 1) (.gpr 21)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 89) entry 2 771
    rfl rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 90) entry 3 1
    rfl rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 91) entry 4 0
    rfl rfl rfl
  have jump := request_start_jump entry c5
  exact r0.append (r1.append (r2.append (r3.append (r4.append (jump)))))

end Discv5.OnPong.ARM64
