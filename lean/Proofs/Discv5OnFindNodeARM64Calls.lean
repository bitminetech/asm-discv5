import Proofs.Discv5OnFindNodeARM64Jumps

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def msg_fieldCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC base 8)
  let u := update t 1 1 (sitePC base 9)
  (u.writeReg64 .lr (sitePC base 10)).setPC (childPC base .msg_field)

def msg_fieldEvents (base : Address) : List Access :=
  [mark base 7,mark base 8,mark base 9]

theorem msg_field_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (msg_fieldEvents initial.pc) (msg_fieldCall initial.pc s) := by
  let t := update s 28 (s.readReg64 (.gpr 0)) (sitePC initial.pc 8)
  obtain ⟨r0,c1⟩ := cur.reg (j := 8) entry 28 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 28) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 9) entry 1 1
    rfl rfl rfl
  have jump := msg_field_jump entry c2
  exact r0.append (r1.append (jump))

def item_uintCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 31)
  (t.writeReg64 .lr (sitePC base 32)).setPC (childPC base .item_uint)

def item_uintEvents (base : Address) : List Access :=
  [mark base 30,mark base 31]

theorem item_uint_call (entry : SaveEntry initial) (cur : Cursor initial 30 s) :
    Replay initial.pc (continuation initial) s (item_uintEvents initial.pc) (item_uintCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 31) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  have jump := item_uint_jump entry c1
  exact r0.append (jump)

def log_distanceCall (base : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 25)) (sitePC base 80)
  (t.writeReg64 .lr (sitePC base 81)).setPC (childPC base .log_distance)

def log_distanceEvents (base : Address) : List Access :=
  [mark base 79,mark base 80]

theorem log_distance_call (entry : SaveEntry initial) (cur : Cursor initial 79 s) :
    Replay initial.pc (continuation initial) s (log_distanceEvents initial.pc) (log_distanceCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 80) entry 1 (s.readReg64 (.gpr 25))
    (move_gpr initial.pc s (.gpr 1) (.gpr 25)) rfl rfl
  have jump := log_distance_jump entry c1
  exact r0.append (jump)

def nodes_packCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 92)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC base 93)
  let v := update u 2 0 (sitePC base 94)
  let w := update v 3 0 (sitePC base 95)
  (w.writeReg64 .lr (sitePC base 96)).setPC (childPC base .nodes_pack)

def nodes_packEvents (base : Address) : List Access :=
  [mark base 91,mark base 92,mark base 93,mark base 94,mark base 95]

theorem nodes_pack_call (entry : SaveEntry initial) (cur : Cursor initial 91 s) :
    Replay initial.pc (continuation initial) s (nodes_packEvents initial.pc) (nodes_packCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 92)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC initial.pc 93)
  let v := update u 2 0 (sitePC initial.pc 94)
  obtain ⟨r0,c1⟩ := cur.reg (j := 92) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 93) entry 1 (t.readReg64 (.gpr 23))
    (move_gpr initial.pc t (.gpr 1) (.gpr 23)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 94) entry 2 0
    rfl rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 95) entry 3 0
    rfl rfl rfl
  have jump := nodes_pack_jump entry c4
  exact r0.append (r1.append (r2.append (r3.append (jump))))

def nodes_pack_4Call (base : Address) (s : State) :=
  let t := update s 3 (s.readReg64 (.gpr 0)) (sitePC base 97)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC base 98)
  let v := update u 1 (u.readReg64 (.gpr 23)) (sitePC base 99)
  let w := update v 2 1 (sitePC base 100)
  (w.writeReg64 .lr (sitePC base 101)).setPC (childPC base .nodes_pack)

def nodes_pack_4Events (base : Address) : List Access :=
  [mark base 96,mark base 97,mark base 98,mark base 99,mark base 100]

theorem nodes_pack_4_call (entry : SaveEntry initial) (cur : Cursor initial 96 s) :
    Replay initial.pc (continuation initial) s (nodes_pack_4Events initial.pc) (nodes_pack_4Call initial.pc s) := by
  let t := update s 3 (s.readReg64 (.gpr 0)) (sitePC initial.pc 97)
  let u := update t 0 (t.readReg64 (.gpr 28)) (sitePC initial.pc 98)
  let v := update u 1 (u.readReg64 (.gpr 23)) (sitePC initial.pc 99)
  obtain ⟨r0,c1⟩ := cur.reg (j := 97) entry 3 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 3) (.gpr 0)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 98) entry 0 (t.readReg64 (.gpr 28))
    (move_gpr initial.pc t (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 99) entry 1 (u.readReg64 (.gpr 23))
    (move_gpr initial.pc u (.gpr 1) (.gpr 23)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 100) entry 2 1
    rfl rfl rfl
  have jump := nodes_pack_jump_4 entry c4
  exact r0.append (r1.append (r2.append (r3.append (jump))))

end Discv5.OnFindNode.ARM64
