import Proofs.Discv5PacketEncodeARM64SeqArgs

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def ctr1 (s : State) := ((s).writeReg64 .x0 (s.readReg64 (.gpr 20))).advancePC
def ctr2 (s : State) := ((ctr1 s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 0#64)).advancePC
def ctr3 (s : State) := ((ctr2 s).writeReg64 .x2 (s.sp + 0#64)).advancePC
def ctrArgs (s : State) := ((ctr3 s).writeReg64 .x3 (s.sp + 520#64)).advancePC

def ctrTrace (s : State) : List (State × Instr) :=
  [(s, .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0),
   (ctr1 s, .addSubImm .W64 .ADD .x1 (.gpr 19) 0 false),
   (ctr2 s, .addSubImm .W64 .ADD .x2 .sp 0 false),
   (ctr3 s, .addSubImm .W64 .ADD .x3 .sp 520 false)]

theorem ctr_path (rel : Relocations base p calls) (start : Cursor base calls 112 s) :
    let t := ctrArgs s
    Path base calls s (ctrTrace s) t ∧ Cursor base calls 116 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 20) ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 0#64 ∧
    t.readReg64 .x2 = s.sp + 0#64 ∧
    t.readReg64 .x3 = s.sp + 520#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := ctr1 s
  have c1 : Cursor base calls 113 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0) s = u1 :=
    Discv5.Action.ARM64.move_gpr base s .x0 (.gpr 20)
  let u2 := ctr2 s
  have c2 : Cursor base calls 114 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 0 false) u1 = u2 :=
    Discv5.Bucket.ARM64.add_imm base u1 .x1 (.gpr 19) 0
  let u3 := ctr3 s
  have c3 : Cursor base calls 115 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.addSubImm .W64 .ADD .x2 .sp 0 false) u2 = u3 :=
    Discv5.Bucket.ARM64.add_imm base u2 .x2 .sp 0
  let u4 := ctrArgs s
  have c4 : Cursor base calls 116 u4 := by
    refine ⟨start.live,?_,start.image⟩
    change u3.pc + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]
    rfl
  have e3 : (program base calls).evalInst (.addSubImm .W64 .ADD .x3 .sp 520 false) u3 = u4 :=
    Discv5.Bucket.ARM64.add_imm base u3 .x3 .sp 520
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (c3.more rel rfl e3 (.done _)))),c4,rfl,rfl,rfl,rfl,rfl,rfl⟩

def gcm1 (s : State) := ((s).writeReg64 .x0 (s.readReg64 (.gpr 21))).advancePC
def gcm2 (s : State) := ((gcm1 s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 16#64)).advancePC
def gcm3 (s : State) := ((gcm2 s).writeReg64 .x2 (s.readReg64 (.gpr 22))).advancePC
def gcm4 (s : State) := ((gcm3 s).writeReg64 .x3 (s.readReg64 (.gpr 19) + 528#64)).advancePC
def gcmArgs (s : State) := ((gcm4 s).writeReg64 .x4 (s.sp + 1040#64)).advancePC

def gcmTrace (s : State) : List (State × Instr) :=
  [(s, .logicalShift .W64 .ORR .x0 .xzr (.gpr 21) .LSL 0),
   (gcm1 s, .addSubImm .W64 .ADD .x1 (.gpr 19) 16 false),
   (gcm2 s, .logicalShift .W64 .ORR .x2 .xzr (.gpr 22) .LSL 0),
   (gcm3 s, .addSubImm .W64 .ADD .x3 (.gpr 19) 528 false),
   (gcm4 s, .addSubImm .W64 .ADD .x4 .sp 1040 false)]

theorem gcm_path (rel : Relocations base p calls) (start : Cursor base calls 136 s) :
    let t := gcmArgs s
    Path base calls s (gcmTrace s) t ∧ Cursor base calls 141 t ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 21) ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 16#64 ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x3 = s.readReg64 (.gpr 19) + 528#64 ∧
    t.readReg64 .x4 = s.sp + 1040#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := gcm1 s
  have c1 : Cursor base calls 137 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.logicalShift .W64 .ORR .x0 .xzr (.gpr 21) .LSL 0) s = u1 :=
    Discv5.Action.ARM64.move_gpr base s .x0 (.gpr 21)
  let u2 := gcm2 s
  have c2 : Cursor base calls 138 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 16 false) u1 = u2 :=
    Discv5.Bucket.ARM64.add_imm base u1 .x1 (.gpr 19) 16
  let u3 := gcm3 s
  have c3 : Cursor base calls 139 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.logicalShift .W64 .ORR .x2 .xzr (.gpr 22) .LSL 0) u2 = u3 :=
    Discv5.Action.ARM64.move_gpr base u2 .x2 (.gpr 22)
  let u4 := gcm4 s
  have c4 : Cursor base calls 140 u4 := by
    refine ⟨start.live,?_,start.image⟩
    change u3.pc + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]
    rfl
  have e3 : (program base calls).evalInst (.addSubImm .W64 .ADD .x3 (.gpr 19) 528 false) u3 = u4 :=
    Discv5.Bucket.ARM64.add_imm base u3 .x3 (.gpr 19) 528
  let u5 := gcmArgs s
  have c5 : Cursor base calls 141 u5 := by
    refine ⟨start.live,?_,start.image⟩
    change u4.pc + 4#64 = _
    rw [c4.pc,sitePC,BitVec.add_assoc]
    rfl
  have e4 : (program base calls).evalInst (.addSubImm .W64 .ADD .x4 .sp 1040 false) u4 = u5 :=
    Discv5.Bucket.ARM64.add_imm base u4 .x4 .sp 1040
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (c3.more rel rfl e3 (c4.more rel rfl e4 (.done _))))),c5,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def toMask1 (s : State) := ((s).writeReg64 .x0 (s.sp + 24#64)).advancePC
def toMask2 (s : State) := ((toMask1 s).writeReg64 .x1 (s.readReg64 (.gpr 19) + 568#64)).advancePC
def toMaskArgs (s : State) := ((toMask2 s).writeReg64 .x2 (s.readReg64 (.gpr 25) - 16#64)).advancePC

def toMaskTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x0 .sp 24 false),
   (toMask1 s, .addSubImm .W64 .ADD .x1 (.gpr 19) 568 false),
   (toMask2 s, .addSubImm .W64 .SUB .x2 (.gpr 25) 16 false)]

theorem toMask_path (rel : Relocations base p calls) (start : Cursor base calls 108 s) :
    let t := toMaskArgs s
    Path base calls s (toMaskTrace s) t ∧ Cursor base calls 111 t ∧
    t.readReg64 .x0 = s.sp + 24#64 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 19) + 568#64 ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 25) - 16#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := toMask1 s
  have c1 : Cursor base calls 109 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x0 .sp 24 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x0 .sp 24
  let u2 := toMask2 s
  have c2 : Cursor base calls 110 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 19) 568 false) u1 = u2 :=
    Discv5.Bucket.ARM64.add_imm base u1 .x1 (.gpr 19) 568
  let u3 := toMaskArgs s
  have c3 : Cursor base calls 111 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.pc + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : (program base calls).evalInst (.addSubImm .W64 .SUB .x2 (.gpr 25) 16 false) u2 = u3 :=
    Discv5.Action.ARM64.sub_imm base u2 .x2 (.gpr 25) 16
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def fromMask1 (s : State) := ((s).writeReg64 .x1 (s.sp + 544#64)).advancePC
def fromMaskArgs (s : State) := ((fromMask1 s).writeReg64 .x2 (s.readReg64 (.gpr 25) - 16#64)).advancePC

def fromMaskTrace (s : State) : List (State × Instr) :=
  [(s, .addSubImm .W64 .ADD .x1 .sp 544 false),
   (fromMask1 s, .addSubImm .W64 .SUB .x2 (.gpr 25) 16 false)]

theorem fromMask_path (rel : Relocations base p calls) (start : Cursor base calls 124 s) :
    let t := fromMaskArgs s
    Path base calls s (fromMaskTrace s) t ∧ Cursor base calls 126 t ∧
    t.readReg64 .x1 = s.sp + 544#64 ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 25) - 16#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp := by
  let u1 := fromMask1 s
  have c1 : Cursor base calls 125 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .ADD .x1 .sp 544 false) s = u1 :=
    Discv5.Bucket.ARM64.add_imm base s .x1 .sp 544
  let u2 := fromMaskArgs s
  have c2 : Cursor base calls 126 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.pc + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : (program base calls).evalInst (.addSubImm .W64 .SUB .x2 (.gpr 25) 16 false) u1 = u2 :=
    Discv5.Action.ARM64.sub_imm base u1 .x2 (.gpr 25) 16
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
