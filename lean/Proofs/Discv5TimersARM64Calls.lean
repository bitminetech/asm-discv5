import Proofs.Discv5TimersARM64Jumps

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def request_endCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 25)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 26)
  (u.writeReg64 .lr (sitePC base 27)).setPC (childPC base .request_end)

def request_endEvents (base : Address) : List Access :=
  [mark base 24,mark base 25,mark base 26]

theorem request_end_call (entry : SaveEntry initial) (cur : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s (request_endEvents initial.pc) (request_endCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 25)
  obtain ⟨r0,c1⟩ := cur.reg (j := 25) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 26) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  have jump := request_end_jump entry c2
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 56)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC base 57)
  let v := update u 2 513 (sitePC base 58)
  let w := update v 3 0 (sitePC base 59)
  let y := update w 4 0 (sitePC base 60)
  (y.writeReg64 .lr (sitePC base 61)).setPC (childPC base .request_start)

def request_startEvents (base : Address) : List Access :=
  [mark base 55,mark base 56,mark base 57,mark base 58,mark base 59,mark base 60]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 55 s) :
    Replay initial.pc (continuation initial) s (request_startEvents initial.pc) (request_startCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 56)
  let u := update t 1 (t.readReg64 (.gpr 23)) (sitePC initial.pc 57)
  let v := update u 2 513 (sitePC initial.pc 58)
  let w := update v 3 0 (sitePC initial.pc 59)
  obtain ⟨r0,c1⟩ := cur.reg (j := 56) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 57) entry 1 (t.readReg64 (.gpr 23))
    (move_gpr initial.pc t (.gpr 1) (.gpr 23)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 58) entry 2 513
    rfl rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 59) entry 3 0
    rfl rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 60) entry 4 0
    rfl rfl rfl
  have jump := request_start_jump entry c5
  exact r0.append (r1.append (r2.append (r3.append (r4.append (jump)))))

def lookup_startCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 78)
  let u := update t 1 (t.readReg64 (.gpr 19) + 72#64) (sitePC base 79)
  (u.writeReg64 .lr (sitePC base 80)).setPC (childPC base .lookup_start)

def lookup_startEvents (base : Address) : List Access :=
  [mark base 77,mark base 78,mark base 79]

theorem lookup_start_call (entry : SaveEntry initial) (cur : Cursor initial 77 s) :
    Replay initial.pc (continuation initial) s (lookup_startEvents initial.pc) (lookup_startCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 78)
  obtain ⟨r0,c1⟩ := cur.reg (j := 78) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 79) entry 1 (t.readReg64 (.gpr 19) + 72#64)
    (add_imm initial.pc t (.gpr 1) (.gpr 19) 72) rfl rfl
  have jump := lookup_start_jump entry c2
  exact r0.append (r1.append (jump))

def lookup_advanceCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 87)
  let u := update t 1 (t.readReg64 (.gpr 20)) (sitePC base 88)
  (u.writeReg64 .lr (sitePC base 89)).setPC (childPC base .lookup_advance)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 86,mark base 87,mark base 88]

theorem lookup_advance_call (entry : SaveEntry initial) (cur : Cursor initial 86 s) :
    Replay initial.pc (continuation initial) s (lookup_advanceEvents initial.pc) (lookup_advanceCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 87)
  obtain ⟨r0,c1⟩ := cur.reg (j := 87) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 88) entry 1 (t.readReg64 (.gpr 20))
    (move_gpr initial.pc t (.gpr 1) (.gpr 20)) rfl rfl
  have jump := lookup_advance_jump entry c2
  exact r0.append (r1.append (jump))

end Discv5.Timers.ARM64
