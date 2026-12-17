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
  let cleared1 := update w 4 0 (sitePC base 72)
  let cleared2 := update cleared1 5 0 (sitePC base 73)
  let cleared3 := update cleared2 6 0 (sitePC base 74)
  let cleared4 := update cleared3 7 0 (sitePC base 75)
  let cleared5 := update cleared4 8 0 (sitePC base 76)
  let cleared6 := update cleared5 9 0 (sitePC base 77)
  let cleared7 := update cleared6 10 0 (sitePC base 78)
  let cleared8 := update cleared7 11 0 (sitePC base 79)
  let cleared9 := update cleared8 12 0 (sitePC base 80)
  let cleared10 := update cleared9 13 0 (sitePC base 81)
  let cleared11 := update cleared10 14 0 (sitePC base 82)
  let cleared12 := update cleared11 15 0 (sitePC base 83)
  let cleared13 := update cleared12 16 0 (sitePC base 84)
  let cleared14 := update cleared13 17 0 (sitePC base 85)
  let cleared15 := update cleared14 26 0 (sitePC base 86)
  let cleared16 := update cleared15 27 0 (sitePC base 87)
  (cleared16.writeReg64 .lr (sitePC base 88)).setPC (childPC base .nodes_record)

def nodes_recordEvents (base : Address) : List Access :=
  [mark base 67,mark base 68,mark base 69,mark base 70,mark base 71,mark base 72,mark base 73,mark base 74,mark base 75,mark base 76,mark base 77,mark base 78,mark base 79,mark base 80,mark base 81,mark base 82,mark base 83,mark base 84,mark base 85,mark base 86,mark base 87]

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
  obtain ⟨r4,c5⟩ := c4.reg (j := 72) entry 4 0 rfl rfl rfl
  obtain ⟨r5,c6⟩ := c5.reg (j := 73) entry 5 0 rfl rfl rfl
  obtain ⟨r6,c7⟩ := c6.reg (j := 74) entry 6 0 rfl rfl rfl
  obtain ⟨r7,c8⟩ := c7.reg (j := 75) entry 7 0 rfl rfl rfl
  obtain ⟨r8,c9⟩ := c8.reg (j := 76) entry 8 0 rfl rfl rfl
  obtain ⟨r9,c10⟩ := c9.reg (j := 77) entry 9 0 rfl rfl rfl
  obtain ⟨r10,c11⟩ := c10.reg (j := 78) entry 10 0 rfl rfl rfl
  obtain ⟨r11,c12⟩ := c11.reg (j := 79) entry 11 0 rfl rfl rfl
  obtain ⟨r12,c13⟩ := c12.reg (j := 80) entry 12 0 rfl rfl rfl
  obtain ⟨r13,c14⟩ := c13.reg (j := 81) entry 13 0 rfl rfl rfl
  obtain ⟨r14,c15⟩ := c14.reg (j := 82) entry 14 0 rfl rfl rfl
  obtain ⟨r15,c16⟩ := c15.reg (j := 83) entry 15 0 rfl rfl rfl
  obtain ⟨r16,c17⟩ := c16.reg (j := 84) entry 16 0 rfl rfl rfl
  obtain ⟨r17,c18⟩ := c17.reg (j := 85) entry 17 0 rfl rfl rfl
  obtain ⟨r18,c19⟩ := c18.reg (j := 86) entry 26 0 rfl rfl rfl
  obtain ⟨r19,c20⟩ := c19.reg (j := 87) entry 27 0 rfl rfl rfl
  have jump := nodes_record_jump entry c20
  exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append (r19.append (jump))))))))))))))))))))

def request_endCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 104)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 105)
  let v := update u 2 1 (sitePC base 106)
  (v.writeReg64 .lr (sitePC base 107)).setPC (childPC base .request_end)

def request_endEvents (base : Address) : List Access :=
  [mark base 103,mark base 104,mark base 105,mark base 106]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 103 s) :
    Replay initial.pc (continuation initial) s (request_endEvents initial.pc) (request_endCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 104)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 105)
  obtain ⟨r0,c1⟩ := cur.reg (j := 104) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 105) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 106) entry 2 1
    rfl rfl rfl
  have jump := request_end_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

end Discv5.OnNodes.ARM64
