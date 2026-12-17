import Proofs.Discv5RequestEndARM64Jumps

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def node_findCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 15)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 16)
  (u.writeReg64 .lr (sitePC base 17)).setPC (childPC base .node_find)

def node_findEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16]

theorem node_find_call (entry : SaveEntry initial) (cur : Cursor initial 14 s) :
    Replay initial.pc (continuation initial) s (node_findEvents initial.pc) (node_findCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 15)
  obtain ⟨r0,c1⟩ := cur.reg (j := 15) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 16) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  have jump := node_find_jump entry c2
  exact r0.append (r1.append (jump))

def node_removeCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 35)
  let u := update t 1 (t.readReg64 (.gpr 22)) (sitePC base 36)
  (u.writeReg64 .lr (sitePC base 37)).setPC (childPC base .node_remove)

def node_removeEvents (base : Address) : List Access :=
  [mark base 34,mark base 35,mark base 36]

theorem node_remove_call (entry : SaveEntry initial) (cur : Cursor initial 34 s) :
    Replay initial.pc (continuation initial) s (node_removeEvents initial.pc) (node_removeCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 35)
  obtain ⟨r0,c1⟩ := cur.reg (j := 35) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 36) entry 1 (t.readReg64 (.gpr 22))
    (move_gpr initial.pc t (.gpr 1) (.gpr 22)) rfl rfl
  have jump := node_remove_jump entry c2
  exact r0.append (r1.append (jump))

def candidate_findCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 22)) (sitePC base 53)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 54)
  (u.writeReg64 .lr (sitePC base 55)).setPC (childPC base .candidate_find)

def candidate_findEvents (base : Address) : List Access :=
  [mark base 52,mark base 53,mark base 54]

theorem candidate_find_call (entry : SaveEntry initial) (cur : Cursor initial 52 s) :
    Replay initial.pc (continuation initial) s (candidate_findEvents initial.pc) (candidate_findCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 22)) (sitePC initial.pc 53)
  obtain ⟨r0,c1⟩ := cur.reg (j := 53) entry 0 (s.readReg64 (.gpr 22))
    (move_gpr initial.pc s (.gpr 0) (.gpr 22)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 54) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  have jump := candidate_find_jump entry c2
  exact r0.append (r1.append (jump))

def lookup_advanceCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 62)
  let u := update t 1 (t.readReg64 (.gpr 22)) (sitePC base 63)
  (u.writeReg64 .lr (sitePC base 64)).setPC (childPC base .lookup_advance)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 61,mark base 62,mark base 63]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 61 s) :
    Replay initial.pc (continuation initial) s (lookup_advanceEvents initial.pc) (lookup_advanceCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 62)
  obtain ⟨r0,c1⟩ := cur.reg (j := 62) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 63) entry 1 (t.readReg64 (.gpr 22))
    (move_gpr initial.pc t (.gpr 1) (.gpr 22)) rfl rfl
  have jump := lookup_advance_jump entry c2
  exact r0.append (r1.append (jump))

end Discv5.RequestEnd.ARM64
