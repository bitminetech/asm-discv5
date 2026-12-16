import Proofs.Discv5PacketEncodeARM64Total

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def limitReady (s : State) := (s.writeReg64 .x0 6#64).advancePC

def limitState (base : Addr) (s : State) :=
  selected (limitReady s) (s.readReg64 (.gpr 26)) 1280
    (sitePC base (if 1280#64 < s.readReg64 (.gpr 26) then 148 else 37))

def limitTrace (s : State) : List (State × Instr) :=
  [(s,.moveWide .W64 .MOVZ .x0 6 0)] ++
    compareTrace (limitReady s) 26 1280 .HI 448

theorem limit_path (rel : Relocations base p calls) (start : Cursor base calls 34 s) :
    Path base calls s (limitTrace s) (limitState base s) ∧
    Cursor base calls (if 1280#64 < s.readReg64 (.gpr 26) then 148 else 37) (limitState base s) := by
  let a := limitReady s
  have ca : Cursor base calls 35 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have prepare : Path base calls s [(s,.moveWide .W64 .MOVZ .x0 6 0)] a :=
    start.more rel rfl rfl (.done _)
  unfold limitState
  by_cases large : 1280#64 < s.readReg64 (.gpr 26)
  · rw [if_pos large]
    have test := compare_branch rel ca 36 148 26 1280 .HI 448 true rfl rfl
      (by rw [is_higher]; exact decide_eq_true large) rfl rfl
    exact ⟨prepare.append test.1,test.2⟩
  · rw [if_neg large]
    have test := compare_branch rel ca 36 37 26 1280 .HI 448 false rfl rfl
      (by rw [is_higher]; exact decide_eq_false large) rfl rfl
    exact ⟨prepare.append test.1,test.2⟩

theorem limit_result (base : Addr) (s : State) :
    let t := limitState base s
    t.readReg64 .x0 = 6#64 ∧ t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26) ∧
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.sp = s.sp ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
