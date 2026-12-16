import Proofs.Discv5PacketEncodeARM64Fork

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def widthSub (s : State) :=
  (s.writeReg64 (.gpr 9) (s.readReg64 (.gpr 25) - 39#64)).advancePC

def widthReady (s : State) :=
  ((widthSub s).writeReg64 (.gpr 10) ((s.readReg64 (.gpr 25) - 39#64) >>> 8)).advancePC

def widthTrace (s : State) : List (State × Instr) :=
  [(s,.addSubImm .W64 .SUB (.gpr 9) (.gpr 25) 39 false),
   (widthSub s,.bitfield .W64 .UBFM (.gpr 10) (.gpr 9) 8 63)]

theorem width_path (rel : Relocations base p calls) (start : Cursor base calls 59 s) :
    let t := widthReady s
    let n := s.readReg64 (.gpr 25) - 39#64
    Path base calls s (widthTrace s) t ∧ Cursor base calls 61 t ∧
    t.readReg64 (.gpr 9) = n ∧ t.readReg64 (.gpr 10) = n >>> 8 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem := by
  have c : Cursor base calls 60 (widthSub s) := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have d : Cursor base calls 61 (widthReady s) := by
    refine ⟨start.live,?_,start.image⟩
    change (widthSub s).pc + 4#64 = _
    rw [c.pc,sitePC,BitVec.add_assoc]; rfl
  have first := Discv5.Action.ARM64.sub_imm base s (.gpr 9) (.gpr 25) 39
  have last : (program base calls).evalInst (.bitfield .W64 .UBFM (.gpr 10) (.gpr 9) 8 63)
      (widthSub s) = widthReady s := rfl
  exact ⟨start.more rel rfl first (c.more rel rfl last (.done _)),d,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
