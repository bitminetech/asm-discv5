import Proofs.Discv5RequestEndARM64Select

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem capture_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 18 s) :
    let t := update s 22 (s.readReg64 (.gpr 0)) (sitePC initial.pc 19)
    Replay initial.pc (continuation initial) s [mark initial.pc 18] t ∧ Cursor initial 19 t :=
  cur.reg (j := 19) entry 22 (s.readReg64 (.gpr 0)) (move_gpr initial.pc s (.gpr 22) (.gpr 0)) rfl rfl

theorem one_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 21 s) :
    let t := update s 9 1 (sitePC initial.pc 22)
    Replay initial.pc (continuation initial) s [mark initial.pc 21] t ∧ Cursor initial 22 t :=
  cur.reg (j := 22) entry 9 1 rfl rfl rfl

end Discv5.RequestEnd.ARM64
