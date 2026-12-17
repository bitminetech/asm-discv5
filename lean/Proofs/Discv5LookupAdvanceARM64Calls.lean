import Proofs.Discv5LookupAdvanceARM64Jumps

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def lookup_distancesCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 19)) (sitePC base 47)
  let u := update t 1 (t.readReg64 (.gpr 22)) (sitePC base 48)
  (u.writeReg64 .lr (sitePC base 49)).setPC (childPC base .lookup_distances)

def lookup_distancesEvents (base : Address) : List Access :=
  [mark base 46,mark base 47,mark base 48]

theorem lookup_distances_call (entry : SaveEntry initial) (cur : Cursor initial 46 s) :
    Replay initial.pc (continuation initial) s (lookup_distancesEvents initial.pc) (lookup_distancesCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 19)) (sitePC initial.pc 47)
  obtain ⟨r0,c1⟩ := cur.reg (j := 47) entry 0 (s.readReg64 (.gpr 19))
    (move_gpr initial.pc s (.gpr 0) (.gpr 19)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 48) entry 1 (t.readReg64 (.gpr 22))
    (move_gpr initial.pc t (.gpr 1) (.gpr 22)) rfl rfl
  have jump := lookup_distances_jump entry c2
  exact r0.append (r1.append (jump))

def request_startCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 54)
  let u := update t 1 (t.readReg64 (.gpr 22)) (sitePC base 55)
  (u.writeReg64 .lr (sitePC base 56)).setPC (childPC base .request_start)

def request_startEvents (base : Address) : List Access :=
  [mark base 53,mark base 54,mark base 55]

theorem request_start_call (entry : SaveEntry initial) (cur : Cursor initial 53 s) :
    Replay initial.pc (continuation initial) s (request_startEvents initial.pc) (request_startCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 54)
  obtain ⟨r0,c1⟩ := cur.reg (j := 54) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 55) entry 1 (t.readReg64 (.gpr 22))
    (move_gpr initial.pc t (.gpr 1) (.gpr 22)) rfl rfl
  have jump := request_start_jump entry c2
  exact r0.append (r1.append (jump))

end Discv5.LookupAdvance.ARM64
