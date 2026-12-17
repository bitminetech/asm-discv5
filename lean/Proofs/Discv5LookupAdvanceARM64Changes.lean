import Proofs.Discv5LookupAdvanceARM64Limit

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def markPendingTrace (base q : Address) : List Access :=
  [mark base 57,⟨sitePC base 58,none,some ((q+104),8)⟩]

def markPending (base q : Address) (s : State) :=
  let t := update s 9 1 (sitePC base 58)
  putWord t (sitePC base 59) (q+104) 1

theorem markPending_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s) (arg : s.readReg64 (.gpr 22) = q)
    (grant : s.mem.canWrite (q+104) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+104) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (markPendingTrace initial.pc q) (markPending initial.pc q s) ∧
      Cursor initial 59 (markPending initial.pc q s) := by
  obtain ⟨a,ct⟩ := cur.reg (j := 58) entry 9 1 rfl rfl rfl
  obtain ⟨b,cu⟩ := ct.store (j := 59) entry (.gpr 9) 22 104 (q+104) 1
    (congrArg (fun y => y+104) arg) rfl rfl rfl grant sep
  exact ⟨a.append b,cu⟩

def deactivateTrace (base q : Address) : List Access :=
  [⟨sitePC base 66,none,some ((q+32),8)⟩]

def deactivate (base q : Address) (s : State) :=
  putWord s (sitePC base 67) (q+32) 0

theorem deactivate_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 66 s) (arg : s.readReg64 (.gpr 19) = q)
    (grant : s.mem.canWrite (q+32) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+32) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (deactivateTrace initial.pc q) (deactivate initial.pc q s) ∧
      Cursor initial 67 (deactivate initial.pc q s) := by
  exact cur.store (j := 67) entry .xzr 19 32 (q+32) 0 (by rw [arg]) rfl rfl rfl grant sep

end Discv5.LookupAdvance.ARM64
