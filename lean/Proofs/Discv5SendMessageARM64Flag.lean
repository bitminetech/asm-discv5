import Proofs.Discv5SendMessageARM64Prepare

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (add_gpr)

set_option maxRecDepth 18000

def flagTrace (base work : Address) : List Access :=
  [mark base 11,mark base 12,mark base 13,⟨sitePC base 14,none,some (work+1200+32,8)⟩]

def flagged (s : State) (base work : Address) :=
  let a := update s 22 1200 (sitePC base 12)
  let b := update a 22 (work+1200) (sitePC base 13)
  let c := update b 9 0 (sitePC base 14)
  putWord c (sitePC base 15) (work+1200+32) 0

theorem flag_run {initial s : State} (entry : SaveEntry initial)
    (start : Cursor initial 11 s) {work : Address}
    (arg : s.readReg64 (.gpr 28) = work)
    (grant : s.mem.canWrite (work+1200+32) 8 = true)
    (outside : ∀ z < 8, ¬(callerCode initial).Contains (work+1200+32+BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (flagTrace initial.pc work) (flagged s initial.pc work) ∧
    Cursor initial 15 (flagged s initial.pc work) := by
  obtain ⟨r11,c12⟩ := start.reg (j := 12) entry 22 1200 rfl rfl rfl
  obtain ⟨r12,c13⟩ := c12.reg (j := 13) entry 22 (work+1200) (by
    refine (add_gpr initial.pc _ (.gpr 22) (.gpr 28) (.gpr 22)).trans ?_
    exact congrArg (fun v => ((update s 22 1200 (sitePC initial.pc 12)).writeReg64
      (.gpr 22) (v+1200#64)).advancePC) arg) rfl rfl
  obtain ⟨r13,c14⟩ := c13.reg (j := 14) entry 9 0 rfl rfl rfl
  obtain ⟨r14,c15⟩ := c14.store (j := 15) entry (.gpr 9) 22 32 (work+1200+32) 0
    rfl rfl rfl rfl grant outside
  exact ⟨r11.append (r12.append (r13.append r14)),c15⟩

end Discv5.SendMessage.ARM64
