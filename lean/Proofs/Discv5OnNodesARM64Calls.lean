import Proofs.Discv5OnNodesARM64Jumps

namespace Discv5.OnNodes.ARM64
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

def msg_field_2Call (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 19)
  let u := update t 1 2 (sitePC base 20)
  (u.writeReg64 .lr (sitePC base 21)).setPC (childPC base .msg_field)

def msg_field_2Events (base : Address) : List Access :=
  [mark base 18,mark base 19,mark base 20]

theorem msg_field_2_call (entry : SaveEntry initial) (cur : Cursor initial 18 s) :
    Replay initial.pc (continuation initial) s (msg_field_2Events initial.pc) (msg_field_2Call initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 19)
  obtain ⟨r0,c1⟩ := cur.reg (j := 19) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 20) entry 1 2
    rfl rfl rfl
  have jump := msg_field_jump_2 entry c2
  exact r0.append (r1.append (jump))

def load_beCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28) + 64#64) (sitePC base 27)
  let u := update t 1 8 (sitePC base 28)
  (u.writeReg64 .lr (sitePC base 29)).setPC (childPC base .load_be)

def load_beEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28]

theorem load_be_call (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (load_beEvents initial.pc) (load_beCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28) + 64#64) (sitePC initial.pc 27)
  obtain ⟨r0,c1⟩ := cur.reg (j := 27) entry 0 (s.readReg64 (.gpr 28) + 64#64)
    (add_imm initial.pc s (.gpr 0) (.gpr 28) 64) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 28) entry 1 8
    rfl rfl rfl
  have jump := load_be_jump entry c2
  exact r0.append (r1.append (jump))

def request_matchCall (base : Address) (s : State) :=
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC base 30)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 31)
  let v := update u 1 (u.readReg64 (.gpr 28) + 176#64) (sitePC base 32)
  let w := update v 3 3 (sitePC base 33)
  (w.writeReg64 .lr (sitePC base 34)).setPC (childPC base .request_match)

def request_matchEvents (base : Address) : List Access :=
  [mark base 29,mark base 30,mark base 31,mark base 32,mark base 33]

theorem request_match_call (entry : SaveEntry initial) (cur : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s (request_matchEvents initial.pc) (request_matchCall initial.pc s) := by
  let t := update s 2 (s.readReg64 (.gpr 0)) (sitePC initial.pc 30)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC initial.pc 31)
  let v := update u 1 (u.readReg64 (.gpr 28) + 176#64) (sitePC initial.pc 32)
  obtain ⟨r0,c1⟩ := cur.reg (j := 30) entry 2 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 2) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 31) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 32) entry 1 (u.readReg64 (.gpr 28) + 176#64)
    (add_imm initial.pc u (.gpr 1) (.gpr 28) 176) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 33) entry 3 3
    rfl rfl rfl
  have jump := request_match_jump entry c4
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def nodes_recordCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 68)
  let u := update t 1 (t.readReg64 (.gpr 24)) (sitePC base 69)
  let v := update u 2 (u.readReg64 (.gpr 19)) (sitePC base 70)
  let w := update v 3 (v.readReg64 (.gpr 23)) (sitePC base 71)
  (w.writeReg64 .lr (sitePC base 72)).setPC (childPC base .nodes_record)

def nodes_recordEvents (base : Address) : List Access :=
  [mark base 67,mark base 68,mark base 69,mark base 70,mark base 71]

theorem nodes_record_call (entry : SaveEntry initial) (cur : Cursor initial 67 s) :
    Replay initial.pc (continuation initial) s (nodes_recordEvents initial.pc) (nodes_recordCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 68)
  let u := update t 1 (t.readReg64 (.gpr 24)) (sitePC initial.pc 69)
  let v := update u 2 (u.readReg64 (.gpr 19)) (sitePC initial.pc 70)
  obtain ⟨r0,c1⟩ := cur.reg (j := 68) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 69) entry 1 (t.readReg64 (.gpr 24))
    (move_gpr initial.pc t (.gpr 1) (.gpr 24)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 70) entry 2 (u.readReg64 (.gpr 19))
    (move_gpr initial.pc u (.gpr 2) (.gpr 19)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 71) entry 3 (v.readReg64 (.gpr 23))
    (move_gpr initial.pc v (.gpr 3) (.gpr 23)) rfl rfl
  have jump := nodes_record_jump entry c4
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def request_endCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 88)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 89)
  let v := update u 2 1 (sitePC base 90)
  (v.writeReg64 .lr (sitePC base 91)).setPC (childPC base .request_end)

def request_endEvents (base : Address) : List Access :=
  [mark base 87,mark base 88,mark base 89,mark base 90]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 87 s) :
    Replay initial.pc (continuation initial) s (request_endEvents initial.pc) (request_endCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 88)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 89)
  obtain ⟨r0,c1⟩ := cur.reg (j := 88) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 89) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 90) entry 2 1
    rfl rfl rfl
  have jump := request_end_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

end Discv5.OnNodes.ARM64
