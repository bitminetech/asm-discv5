import Proofs.Discv5LookupAdvanceARM64Table

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def indexed (base q origin : Address) (s : State) :=
  let t := update s 9 (q-origin) (sitePC base 18)
  let u := update t 10 1848 (sitePC base 19)
  let v := update u 24 ((q-origin) / 1848) (sitePC base 20)
  let w := update v 20 0 (sitePC base 21)
  update w 21 0 (sitePC base 22)

def indexTrace (base : Address) := [mark base 17,mark base 18,mark base 19,mark base 20,mark base 21]

theorem index_run {initial s : State} {q origin : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (look : s.readReg64 (.gpr 19) = q)
    (start : s.readReg64 (.gpr 9) = origin) :
    Replay initial.pc (continuation initial) s (indexTrace initial.pc) (indexed initial.pc q origin s) ∧
      Cursor initial 22 (indexed initial.pc q origin s) := by
  let t := update s 9 (q-origin) (sitePC initial.pc 18)
  let u := update t 10 1848 (sitePC initial.pc 19)
  have difference := Discv5.Action.ARM64.sub_gpr initial.pc s (.gpr 9) (.gpr 19) (.gpr 9)
  rw [look,start] at difference
  obtain ⟨a,ct⟩ := cur.reg (j := 18) entry 9 (q-origin) difference rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 19) entry 10 1848 rfl rfl rfl
  have divide : (program initial.pc).evalInst instructions[19]! u =
      (u.writeReg64 (.gpr 24) ((q-origin) / 1848)).advancePC := by
    change execInstWithSvc noSyscalls (.dataProc2 .W64 .UDIV (.gpr 24) (.gpr 9) (.gpr 10)) u = _
    simp only [execInstWithSvc]
    rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 20) entry 24 _ divide rfl rfl
  obtain ⟨d,cw⟩ := cv.reg (j := 21) entry 20 0 rfl rfl rfl
  obtain ⟨e,cx⟩ := cw.reg (j := 22) entry 21 0 rfl rfl rfl
  exact ⟨a.append (b.append (c.append (d.append e))),cx⟩

end Discv5.LookupAdvance.ARM64
