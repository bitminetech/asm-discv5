import Proofs.Discv5RequestEndARM64Increment

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def clockTrace (base work : Address) : List Access := [⟨sitePC base 28,some ((work+24#64),8),none⟩]

def clockState (base now : Address) (s : State) :=
  update s 10 now (sitePC base 29)

theorem clock_run {initial s : State} {work now : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) (arg : s.readReg64 (.gpr 28) = work)
    (grant : s.mem.canRead (work+24#64) 8 = true)
    (word : s.mem.read64 (work+24) = now) :
    Replay initial.pc (continuation initial) s (clockTrace initial.pc work) (clockState initial.pc now s) ∧
      Cursor initial 29 (clockState initial.pc now s) := by
  exact cur.load (j := 29) entry 10 28 24 (work+24) now (by decide)
    (congrArg (fun a => a+24) arg) word rfl rfl grant

def timestampTrace (base q : Address) : List Access := [⟨sitePC base 29,none,some ((q+128#64),8)⟩]

def timestampState (base q v : Address) (s : State) :=
  putWord s (sitePC base 30) (q+128#64) v

theorem timestamp_run {initial s : State} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) (arg : s.readReg64 (.gpr 22) = q) (value : s.readReg64 (.gpr 10) = v)
    (grant : s.mem.canWrite (q+128#64) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+128#64) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (timestampTrace initial.pc q) (timestampState initial.pc q v s) ∧
      Cursor initial 30 (timestampState initial.pc q v s) := by
  exact cur.store (j := 30) entry 10 22 128 (q+128#64) v
    (congrArg (fun a => a+128#64) arg) value rfl rfl grant sep

def answerTrace (base q : Address) : List Access := [⟨sitePC base 60,none,some ((q+104#64),8)⟩]

def answerState (base q v : Address) (s : State) :=
  putWord s (sitePC base 61) (q+104#64) v

theorem answer_run {initial s : State} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s) (arg : s.readReg64 (.gpr 0) = q) (value : s.readReg64 (.gpr 9) = v)
    (grant : s.mem.canWrite (q+104#64) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+104#64) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (answerTrace initial.pc q) (answerState initial.pc q v s) ∧
      Cursor initial 61 (answerState initial.pc q v s) := by
  exact cur.store (j := 61) entry 9 0 104 (q+104#64) v
    (congrArg (fun a => a+104#64) arg) value rfl rfl grant sep

end Discv5.RequestEnd.ARM64
