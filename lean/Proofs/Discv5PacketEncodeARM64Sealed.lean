import Proofs.Discv5PacketEncodeARM64Word

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def tailSource1 (s : State) := ((s).writeReg64 .x0 (s.readReg64 (.gpr 27))).advancePC
def tailSource2 (s : State) := ((tailSource1 s).writeReg64 .x1 (s.sp + 1064#64)).advancePC
def tailSourceArgs (s : State) := ((tailSource2 s).writeReg64 (.gpr 9) (s.sp + 1040#64)).advancePC

def tailSourceTrace (s : State) : List (State × Instr) :=
  [(s, .logicalShift .W64 .ORR .x0 .xzr (.gpr 27) .LSL 0),
   (tailSource1 s, .addSubImm .W64 .ADD .x1 .sp 1064 false),
   (tailSource2 s, .addSubImm .W64 .ADD (.gpr 9) .sp 1040 false)]

theorem tailSource_path (rel : Relocations base p calls) (start : Cursor base calls 142 s) :
    let t := tailSourceArgs s
    Path base calls s (tailSourceTrace s) t ∧ Cursor base calls 145 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 27) ∧
    t.readReg64 .x1 = s.sp + 1064#64 ∧
    t.readReg64 (.gpr 9) = s.sp + 1040#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := tailSource1 s
  have c1 : Cursor base calls 143 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.logicalShift .W64 .ORR .x0 .xzr (.gpr 27) .LSL 0) s = u1 :=
    Discv5.Action.ARM64.move_gpr base s .x0 (.gpr 27)
  let u2 := tailSource2 s
  have c2 : Cursor base calls 144 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 .sp 1064 false) u1 = u2 :=
    Discv5.Bucket.ARM64.add_imm base u1 .x1 .sp 1064
  let u3 := tailSourceArgs s
  have c3 : Cursor base calls 145 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 1040 false) u2 = u3 :=
    Discv5.Bucket.ARM64.add_imm base u2 (.gpr 9) .sp 1040
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def sealedArgs (s : State) (n : Addr) :=
  ((tailSourceArgs s).writeReg64 .x2 n).advancePC

def sealedTrace (s : State) : List (State × Instr) :=
  tailSourceTrace s ++ [(tailSourceArgs s,.ldr .W64 .X64 false .x2 (.Offset (.gpr 9) 16))]

theorem sealed_path (rel : Relocations base p calls) (start : Cursor base calls 142 s)
    {n : Addr} (grant : s.mem.canRead (s.sp + 1056#64) 8 = true)
    (size : s.mem.read64 (s.sp + 1056#64) = n) :
    let t := sealedArgs s n
    Path base calls s (sealedTrace s) t ∧ Cursor base calls 146 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 27) ∧ t.readReg64 .x1 = s.sp + 1064#64 ∧
    t.readReg64 .x2 = n ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  obtain ⟨run,c,_,_,ptr,mem,_⟩ := tailSource_path rel start
  have addr : (tailSourceArgs s).readReg64 (.gpr 9) + 16#64 = s.sp + 1056#64 := by
    rw [ptr,BitVec.add_assoc]; rfl
  have last := Discv5.Action.ARM64.load_gpr base (tailSourceArgs s) 2 9 16#64
    (by rw [addr,mem,grant])
  rw [addr,mem,size] at last
  refine ⟨run.append (c.more rel rfl last (.done _)),⟨start.live,?_,start.image⟩,
    rfl,rfl,rfl,rfl,rfl⟩
  change (tailSourceArgs s).pc + 4#64 = _
  rw [c.pc,sitePC,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.ARM64
