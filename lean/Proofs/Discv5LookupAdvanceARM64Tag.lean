import Proofs.Discv5LookupAdvanceARM64Finish

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def packedTag (slot : Address) : Address := (slot <<< 16) ||| 259

def tagged (base slot : Address) (s : State) :=
  let t := update s 3 (s.readReg64 (.gpr 1)) (sitePC base 50)
  let u := update t 4 (s.readReg64 (.gpr 0)) (sitePC base 51)
  let v := update u 9 259 (sitePC base 52)
  update v 2 (packedTag slot) (sitePC base 53)

def tagTrace (base : Address) := [mark base 49,mark base 50,mark base 51,mark base 52]

theorem tag_run {initial s : State} {slot : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s) (tag : s.readReg64 (.gpr 24) = slot) :
    Replay initial.pc (continuation initial) s (tagTrace initial.pc) (tagged initial.pc slot s) ∧
      Cursor initial 53 (tagged initial.pc slot s) := by
  let t := update s 3 (s.readReg64 (.gpr 1)) (sitePC initial.pc 50)
  let u := update t 4 (s.readReg64 (.gpr 0)) (sitePC initial.pc 51)
  let v := update u 9 259 (sitePC initial.pc 52)
  obtain ⟨a,ct⟩ := cur.reg (j := 50) entry 3 (s.readReg64 (.gpr 1))
    (move_gpr initial.pc s (.gpr 3) (.gpr 1)) rfl rfl
  obtain ⟨b,cu⟩ := ct.reg (j := 51) entry 4 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc t (.gpr 4) (.gpr 0)) rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 52) entry 9 259 rfl rfl rfl
  have effect : (program initial.pc).evalInst instructions[52]! v =
      (v.writeReg64 (.gpr 2) (packedTag slot)).advancePC := by
    rw [packedTag,BitVec.or_comm,← tag]
    rfl
  obtain ⟨d,cw⟩ := cv.reg (j := 53) entry 2 _ effect rfl rfl
  exact ⟨a.append (b.append (c.append d)),cw⟩

end Discv5.LookupAdvance.ARM64
