import Proofs.Discv5LookupStartARM64Member

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def activateTrace (base q : Address) : List Access :=
  [mark base 33,⟨sitePC base 34,none,some ((q+32),8)⟩]

def activate (base q : Address) (s : State) :=
  let t := update s 9 1 (sitePC base 34)
  putWord t (sitePC base 35) (q+32) 1

theorem activate_run {initial s : State} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) (arg : s.readReg64 (.gpr 20) = q)
    (grant : s.mem.canWrite (q+32) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+32) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (activateTrace initial.pc q) (activate initial.pc q s) ∧
      Cursor initial 35 (activate initial.pc q s) := by
  obtain ⟨a,ct⟩ := cur.reg (j := 34) entry 9 1 rfl rfl rfl
  obtain ⟨b,cu⟩ := ct.store (j := 35) entry 9 20 32 (q+32) 1
    (congrArg (fun y => y+32) arg) rfl rfl rfl grant sep
  exact ⟨a.append b,cu⟩

end Discv5.LookupStart.ARM64
