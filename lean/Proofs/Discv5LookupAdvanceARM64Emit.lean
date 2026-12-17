import Proofs.Discv5LookupAdvanceARM64Changes

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


variable {initial s : State}

def emit_doneCall (base ticket : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 68)
  let u := update t 1 (t.readReg64 (.gpr 19)) (sitePC base 69)
  let w := update u 2 ticket (sitePC base 70)
  (w.writeReg64 .lr (sitePC base 71)).setPC (childPC base .emit_done)

def emit_doneEvents (base q : Address) : List Access :=
  [mark base 67,mark base 68,⟨sitePC base 69,some (q+40,8),none⟩,mark base 70]

theorem emit_done_call {q ticket : Address} (entry : SaveEntry initial) (cur : Cursor initial 67 s)
    (arg : s.readReg64 (.gpr 19) = q) (grant : s.mem.canRead (q+40) 8 = true)
    (word : s.mem.read64 (q+40) = ticket) :
    Replay initial.pc (continuation initial) s (emit_doneEvents initial.pc q)
      (emit_doneCall initial.pc ticket s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 68)
  obtain ⟨r0,c1⟩ := cur.reg (j := 68) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 69) entry 1 (t.readReg64 (.gpr 19))
    (move_gpr initial.pc t (.gpr 1) (.gpr 19)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.load (j := 70) entry 2 19 40 (q+40) ticket (by decide)
    (congrArg (fun x => x+40) arg) word rfl rfl grant
  have jump := emit_done_jump entry c3
  exact r0.append (r1.append (r2.append jump))

end Discv5.LookupAdvance.ARM64
