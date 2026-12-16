import Proofs.Discv5PacketEncodeARM64Save

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def input7 (s : State) : State :=
  ((s).writeReg64 .sp (s.sp - 2352#64)).advancePC
def input8 (s : State) : State :=
  ((input7 s).writeReg64 (.gpr 19) (s.readReg64 .x0)).advancePC
def input9 (s : State) : State :=
  ((input8 s).writeReg64 (.gpr 20) (s.readReg64 .x1)).advancePC
def input10 (s : State) : State :=
  ((input9 s).writeReg64 (.gpr 21) (s.readReg64 .x2)).advancePC
def input11 (s : State) : State :=
  ((input10 s).writeReg64 (.gpr 22) (s.readReg64 .x3)).advancePC
def input12 (s : State) : State :=
  ((input11 s).writeReg64 (.gpr 23) (s.readReg64 .x4)).advancePC
def input13 (s : State) (flag : Addr) : State :=
  ((input12 s).writeReg64 (.gpr 24) (flag)).advancePC
def input14 (s : State) (flag : Addr) : State :=
  ((input13 s flag).writeReg64 .x0 (6#64)).advancePC
def inputs (s : State) (flag : Addr) : State :=
  ((input14 s flag).writeReg64 (.gpr 9) (32#64)).advancePC

def inputTrace (s : State) (flag : Addr) : List (State × Instr) :=
  [(s, .addSubImm .W64 .SUB .sp .sp 2352 false),
   ((input7 s), .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0),
   ((input8 s), .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0),
   ((input9 s), .logicalShift .W64 .ORR (.gpr 21) .xzr .x2 .LSL 0),
   ((input10 s), .logicalShift .W64 .ORR (.gpr 22) .xzr .x3 .LSL 0),
   ((input11 s), .logicalShift .W64 .ORR (.gpr 23) .xzr .x4 .LSL 0),
   ((input12 s), .ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 19) 32)),
   ((input13 s flag), .moveWide .W64 .MOVZ .x0 6 0),
   ((input14 s flag), .moveWide .W64 .MOVZ (.gpr 9) 32 0)]

theorem input_path (rel : Relocations base p calls) (start : Cursor base calls 7 s)
    {flag : Addr} (readable : s.mem.canRead (s.readReg64 .x0 + 32#64) 8 = true)
    (loaded : s.mem.read64 (s.readReg64 .x0 + 32#64) = flag) :
    Path base calls s (inputTrace s flag) (inputs s flag) ∧ Cursor base calls 16 (inputs s flag) := by
  let a := input7 s
  have ca : Cursor base calls 8 a := by
    refine ⟨start.live, ?_, start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc, sitePC, BitVec.add_assoc]
    rfl
  let b := input8 s
  have cb : Cursor base calls 9 b := by
    refine ⟨start.live, ?_, start.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc, sitePC, BitVec.add_assoc]
    rfl
  let c := input9 s
  have cc : Cursor base calls 10 c := by
    refine ⟨start.live, ?_, start.image⟩
    change b.pc + 4#64 = _
    rw [cb.pc, sitePC, BitVec.add_assoc]
    rfl
  let d := input10 s
  have cd : Cursor base calls 11 d := by
    refine ⟨start.live, ?_, start.image⟩
    change c.pc + 4#64 = _
    rw [cc.pc, sitePC, BitVec.add_assoc]
    rfl
  let e := input11 s
  have ce : Cursor base calls 12 e := by
    refine ⟨start.live, ?_, start.image⟩
    change d.pc + 4#64 = _
    rw [cd.pc, sitePC, BitVec.add_assoc]
    rfl
  let f := input12 s
  have cf : Cursor base calls 13 f := by
    refine ⟨start.live, ?_, start.image⟩
    change e.pc + 4#64 = _
    rw [ce.pc, sitePC, BitVec.add_assoc]
    rfl
  let g := input13 s flag
  have cg : Cursor base calls 14 g := by
    refine ⟨start.live, ?_, start.image⟩
    change f.pc + 4#64 = _
    rw [cf.pc, sitePC, BitVec.add_assoc]
    rfl
  let h := input14 s flag
  have ch : Cursor base calls 15 h := by
    refine ⟨start.live, ?_, start.image⟩
    change g.pc + 4#64 = _
    rw [cg.pc, sitePC, BitVec.add_assoc]
    rfl
  let i := inputs s flag
  have ci : Cursor base calls 16 i := by
    refine ⟨start.live, ?_, start.image⟩
    change h.pc + 4#64 = _
    rw [ch.pc, sitePC, BitVec.add_assoc]
    rfl
  have e0 : (program base calls).evalInst (.addSubImm .W64 .SUB .sp .sp 2352 false) s = a :=
    Discv5.Action.ARM64.sub_imm base s .sp .sp 2352
  have e1 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0) a = b :=
    Discv5.Action.ARM64.move_gpr base a (.gpr 19) .x0
  have e2 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0) b = c :=
    Discv5.Action.ARM64.move_gpr base b (.gpr 20) .x1
  have e3 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr .x2 .LSL 0) c = d :=
    Discv5.Action.ARM64.move_gpr base c (.gpr 21) .x2
  have e4 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr .x3 .LSL 0) d = e :=
    Discv5.Action.ARM64.move_gpr base d (.gpr 22) .x3
  have e5 : (program base calls).evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr .x4 .LSL 0) e = f :=
    Discv5.Action.ARM64.move_gpr base e (.gpr 23) .x4
  have ready : f.mem.canRead (f.readReg64 (.gpr 19) + 32#64) 8 = true := readable
  have value : f.mem.read64 (f.readReg64 (.gpr 19) + 32#64) = flag := loaded
  have e6 : (program base calls).evalInst (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 19) 32)) f = g := by
    have step := Discv5.Action.ARM64.load_gpr base f 24 19 32#64 ready
    rw [value] at step
    exact step
  have e7 : (program base calls).evalInst (.moveWide .W64 .MOVZ .x0 6 0) g = h := rfl
  have e8 : (program base calls).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 32 0) h = i := rfl
  refine ⟨?_, ci⟩
  exact (start.more rel rfl e0 (ca.more rel rfl e1
      (cb.more rel rfl e2 (cc.more rel rfl e3
      (cd.more rel rfl e4 (ce.more rel rfl e5
      (cf.more rel rfl e6 (cg.more rel rfl e7
      (ch.more rel rfl e8 (.done _))))))))))

theorem input_abi (s : State) (flag : Addr) :
    let t := inputs s flag
    t.readReg64 (.gpr 19) = s.readReg64 .x0 ∧
    t.readReg64 (.gpr 20) = s.readReg64 .x1 ∧
    t.readReg64 (.gpr 21) = s.readReg64 .x2 ∧
    t.readReg64 (.gpr 22) = s.readReg64 .x3 ∧
    t.readReg64 (.gpr 23) = s.readReg64 .x4 ∧
    t.readReg64 (.gpr 24) = flag ∧ t.readReg64 .x0 = 6#64 ∧ t.readReg64 (.gpr 9) = 32#64 ∧
    t.sp = s.sp - 2352#64 ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
