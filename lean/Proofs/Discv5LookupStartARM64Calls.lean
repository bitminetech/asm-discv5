import Proofs.Discv5LookupStartARM64Jumps

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def emit_doneCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 22)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 23)
  let v := update u 2 0 (sitePC base 24)
  (v.writeReg64 .lr (sitePC base 25)).setPC (childPC base .emit_done)

def emit_doneEvents (base : Address) : List Access :=
  [mark base 21,mark base 22,mark base 23,mark base 24]

theorem emit_done_call (entry : SaveEntry initial) (cur : Cursor initial 21 s) :
    Replay initial.pc (continuation initial) s (emit_doneEvents initial.pc) (emit_doneCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 22)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 23)
  obtain ⟨r0,c1⟩ := cur.reg (j := 22) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 23) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 24) entry 2 0
    rfl rfl rfl
  have jump := emit_done_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

def zeroCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC base 27)
  let u := update t 1 1848 (sitePC base 28)
  (u.writeReg64 .lr (sitePC base 29)).setPC (childPC base .zero)

def zeroEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28]

theorem zero_call (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s (zeroEvents initial.pc) (zeroCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC initial.pc 27)
  obtain ⟨r0,c1⟩ := cur.reg (j := 27) entry 0 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc s (.gpr 0) (.gpr 20)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 28) entry 1 1848
    rfl rfl rfl
  have jump := zero_jump entry c2
  exact r0.append (r1.append (jump))

def copyCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC base 30)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 31)
  let v := update u 2 32 (sitePC base 32)
  (v.writeReg64 .lr (sitePC base 33)).setPC (childPC base .copy)

def copyEvents (base : Address) : List Access :=
  [mark base 29,mark base 30,mark base 31,mark base 32]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s (copyEvents initial.pc) (copyCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 20)) (sitePC initial.pc 30)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC initial.pc 31)
  obtain ⟨r0,c1⟩ := cur.reg (j := 30) entry 0 (s.readReg64 (.gpr 20))
    (move_gpr initial.pc s (.gpr 0) (.gpr 20)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 31) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 32) entry 2 32
    rfl rfl rfl
  have jump := copy_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

def candidate_insertCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 42)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 43)
  let v := update u 2 (u.readReg64 (.gpr 22)) (sitePC base 44)
  (v.writeReg64 .lr (sitePC base 45)).setPC (childPC base .candidate_insert)

def candidate_insertEvents (base : Address) : List Access :=
  [mark base 41,mark base 42,mark base 43,mark base 44]

theorem candidate_insert_call (entry : SaveEntry initial) (cur : Cursor initial 41 s) :
    Replay initial.pc (continuation initial) s (candidate_insertEvents initial.pc) (candidate_insertCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 42)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC initial.pc 43)
  obtain ⟨r0,c1⟩ := cur.reg (j := 42) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 43) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 44) entry 2 (u.readReg64 (.gpr 22))
    (move_gpr initial.pc u (.gpr 2) (.gpr 22)) rfl rfl
  have jump := candidate_insert_jump entry c3
  exact r0.append (r1.append (r2.append (jump)))

def lookup_advanceCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 49)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 50)
  (u.writeReg64 .lr (sitePC base 51)).setPC (childPC base .lookup_advance)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 48,mark base 49,mark base 50]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 48 s) :
    Replay initial.pc (continuation initial) s (lookup_advanceEvents initial.pc) (lookup_advanceCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 49)
  obtain ⟨r0,c1⟩ := cur.reg (j := 49) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 50) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  have jump := lookup_advance_jump entry c2
  exact r0.append (r1.append (jump))

end Discv5.LookupStart.ARM64
