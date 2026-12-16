import Proofs.Discv5PacketEncodeARM64Header

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def messageSize (s : State) (n : Addr) := (s.writeReg64 (.gpr 9) n).advancePC
def withTag (s : State) (n : Addr) := ((messageSize s n).writeReg64 (.gpr 9) (n+16#64)).advancePC
def withMessage (s : State) (n : Addr) :=
  ((withTag s n).writeReg64 (.gpr 26) (s.readReg64 (.gpr 26)+(n+16#64))).advancePC

def totalState (s : State) (n : Addr) :=
  if s.readReg64 (.gpr 24) = 1#64 then s else withMessage s n

def totalTrace (s : State) (n : Addr) : List (State × Instr) :=
  if s.readReg64 (.gpr 24) = 1#64 then [] else
    [(s,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)),
     (messageSize s n,.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 16 false),
     (withTag s n,.addSubShift .W64 .ADD (.gpr 26) (.gpr 26) (.gpr 9) .LSL 0)]

theorem total_path (rel : Relocations base p calls)
    (start : Cursor base calls (if s.readReg64 (.gpr 24) = 1#64 then 34 else 31) s)
    {n : Addr} (readable : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.canRead (s.readReg64 (.gpr 22)+16#64) 8 = true)
    (loaded : s.readReg64 (.gpr 24) ≠ 1#64 → s.mem.read64 (s.readReg64 (.gpr 22)+16#64) = n) :
    Path base calls s (totalTrace s n) (totalState s n) ∧
    Cursor base calls 34 (totalState s n) := by
  by_cases ch : s.readReg64 (.gpr 24) = 1#64
  · simp only [totalTrace,totalState,if_pos ch] at *
    exact ⟨.done _,start⟩
  simp only [totalTrace,totalState,if_neg ch] at *
  let a := messageSize s n
  let b := withTag s n
  have ca : Cursor base calls 32 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 33 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have first := Discv5.Action.ARM64.load_gpr base s 9 22 16#64 (readable ch)
  rw [loaded ch] at first
  have second := Discv5.Bucket.ARM64.add_imm base a (.gpr 9) (.gpr 9) 16
  have last := Discv5.Action.ARM64.add_gpr base b (.gpr 26) (.gpr 26) (.gpr 9)
  refine ⟨start.more rel rfl first (ca.more rel rfl second (cb.more rel rfl last (.done _))),
    start.live,?_,start.image⟩
  change b.pc + 4#64 = _
  rw [cb.pc,sitePC,BitVec.add_assoc]; rfl

theorem total_result (s : State) (n : Addr) :
    let t := totalState s n
    t.readReg64 (.gpr 26) = wireTotal (s.readReg64 (.gpr 24)) (s.readReg64 (.gpr 26)) n ∧
    t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.sp = s.sp ∧ t.mem = s.mem := by
  dsimp only [totalState,wireTotal]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
