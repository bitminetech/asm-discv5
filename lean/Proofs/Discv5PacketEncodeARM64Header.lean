import Proofs.Discv5PacketEncodeARM64Auth

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def headerSize (s : State) := ((s.readReg64 (.gpr 9)) + 39#64)
def headerStep (s : State) := (s.writeReg64 (.gpr 25) (headerSize s)).advancePC
def headerReady (s : State) := ((headerStep s).writeReg64 (.gpr 26) (headerSize s)).advancePC

def headerState (base : Addr) (s : State) :=
  selected (headerReady s) (s.readReg64 (.gpr 24)) 1
    (sitePC base (if s.readReg64 (.gpr 24) = 1#64 then 34 else 31))

def headerTrace (s : State) : List (State × Instr) :=
  [(s,.addSubImm .W64 .ADD (.gpr 25) (.gpr 9) 39 false),
   (headerStep s,.logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 25) .LSL 0)] ++
    compareTrace (headerReady s) 24 1 .EQ 16

theorem header_path (rel : Relocations base p calls) (start : Cursor base calls 27 s) :
    Path base calls s (headerTrace s) (headerState base s) ∧
    Cursor base calls (if s.readReg64 (.gpr 24) = 1#64 then 34 else 31) (headerState base s) := by
  let a := headerStep s
  let b := headerReady s
  have ca : Cursor base calls 28 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 29 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have prepare : Path base calls s
      [(s,.addSubImm .W64 .ADD (.gpr 25) (.gpr 9) 39 false),
       (a,.logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 25) .LSL 0)] b :=
    start.more rel rfl (Discv5.Bucket.ARM64.add_imm base s (.gpr 25) (.gpr 9) 39)
      (ca.more rel rfl (Discv5.Action.ARM64.move_gpr base a (.gpr 26) (.gpr 25)) (.done _))
  unfold headerState
  by_cases ch : s.readReg64 (.gpr 24) = 1#64
  · rw [if_pos ch]
    have test := compare_branch rel cb 30 34 24 1 .EQ 16 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true ch) rfl rfl
    exact ⟨prepare.append test.1,test.2⟩
  · rw [if_neg ch]
    have test := compare_branch rel cb 30 31 24 1 .EQ 16 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false ch) rfl rfl
    exact ⟨prepare.append test.1,test.2⟩

theorem header_result (base : Addr) (s : State) :
    let t := headerState base s
    t.readReg64 (.gpr 25) = headerSize s ∧ t.readReg64 (.gpr 26) = headerSize s ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.sp = s.sp ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
