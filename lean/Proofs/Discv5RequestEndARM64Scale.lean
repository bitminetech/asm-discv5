import Proofs.Discv5RequestEndARM64Liveness

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def slotOffset (j : Fin 4) : Address := BitVec.ofNat 64 (1848*j.val)

theorem address_sum (root : Address) (j : Fin 4) :
    root + 238000 + slotOffset j = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  rw [slotOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

def scaled (base : Address) (j : Fin 4) (s : State) :=
  let t := update s 10 1848 (sitePC base 42)
  update t 9 (slotOffset j) (sitePC base 43)

theorem scale_run {initial s : State} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.readReg64 (.gpr 9) = BitVec.ofNat 64 j.val) :
    Replay initial.pc (continuation initial) s [mark initial.pc 41,mark initial.pc 42]
      (scaled initial.pc j s) ∧ Cursor initial 43 (scaled initial.pc j s) := by
  let t := update s 10 1848 (sitePC initial.pc 42)
  obtain ⟨a,ct⟩ := cur.reg (j := 42) entry 10 1848 rfl rfl rfl
  have value : t.readReg64 (.gpr 9) * t.readReg64 (.gpr 10) = slotOffset j := by
    change s.readReg64 (.gpr 9) * 1848#64 = _
    rw [arg,slotOffset,Nat.mul_comm,BitVec.ofNat_mul]
  refine ⟨a.append ?_,rfl,cur.live,cur.image⟩
  apply (ct.reg (j := 43) entry 9 (slotOffset j) _ rfl rfl).1
  change execInstWithSvc noSyscalls (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 10) .xzr) t =
    (t.writeReg64 (.gpr 9) (slotOffset j)).advancePC
  rw [← value]
  simp [execInstWithSvc,State.readReg64,State.writeReg,State.advancePC]

theorem locate_run {initial s : State} {root : Address} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s)
    (ptr : s.readReg64 (.gpr 10) = root+238000) (idx : s.readReg64 (.gpr 9) = slotOffset j) :
    let t := update s 22 (root + BitVec.ofNat 64 (238000+1848*j.val)) (sitePC initial.pc 50)
    Replay initial.pc (continuation initial) s [mark initial.pc 49] t ∧ Cursor initial 50 t := by
  dsimp only
  rw [← address_sum,← ptr,← idx]
  exact cur.reg (j := 50) entry 22 _
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 22) (.gpr 10) (.gpr 9)) rfl rfl
end Discv5.RequestEnd.ARM64
