import Models.Discv5PacketEncodeARM64
import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5BucketARM64Execute

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

/-- Keep the instruction and pre-state of every step for access and timing proofs. -/
inductive Path (base : Addr) (calls : CallWords) :
    State → List (State × Instr) → State → Prop where
  | done (s : State) : Path base calls s [] s
  | more {s t : State} {op : Instr} {tail : List (State × Instr)}
      (live : s.status = .Running)
      (fetched : (program base calls).fetchMem s.mem s.pc = some op)
      (rest : Path base calls ((program base calls).evalInst op s) tail t) :
      Path base calls s ((s,op) :: tail) t

variable {base : Addr} {p : Children} {calls : CallWords} {s t : State}

structure Cursor (base : Addr) (calls : CallWords) (i : Site) (s : State) : Prop where
  live : s.status = .Running
  pc : s.pc = sitePC base i
  image : ImageLoaded base calls s.mem

theorem Cursor.more {i : Site} {op : Instr} {tail : List (State × Instr)} {u : State}
    (h : Cursor base calls i s) (rel : Relocations base p calls)
    (code : (instructions base p)[i.val]! = op)
    (effect : (program base calls).evalInst op s = u)
    (rest : Path base calls u tail t) :
    Path base calls s ((s,op) :: tail) t := by
  refine .more h.live ?_ (effect.symm ▸ rest)
  rw [h.pc, fetch_image rel h.image, code]

private abbrev x19 := Reg.gpr 19

def record0 (s : State) (off : Addr) := (s.writeReg64 .x1 off).advancePC
def record1 (s : State) (head off : Addr) :=
  ((record0 s off).writeReg64 .x1 (head + off)).advancePC
def record2 (s : State) (head off : Addr) :=
  ((record1 s head off).writeReg64 .x1 (head + off + 200#64)).advancePC
def recordArgs (s : State) (head off count : Addr) :=
  ((record2 s head off).writeReg64 .x2 count).advancePC

def recordTrace (s : State) (head off : Addr) : List (State × Instr) :=
  [(s, .ldr .W64 .X64 false .x1 (.Offset x19 208)),
   (record0 s off, .addSubShift .W64 .ADD .x1 x19 .x1 .LSL 0),
   (record1 s head off, .addSubImm .W64 .ADD .x1 .x1 200 false),
   (record2 s head off, .ldr .W64 .X64 false .x2 (.Offset x19 216))]

theorem record_path (rel : Relocations base p calls) (start : Cursor base calls 80 s)
    {head off count : Addr} (header : s.readReg64 x19 = head)
    (ro : s.mem.canRead (head + 208#64) 8 = true)
    (rn : s.mem.canRead (head + 216#64) 8 = true)
    (offset : s.mem.read64 (head + 208#64) = off)
    (length : s.mem.read64 (head + 216#64) = count) :
    Path base calls s (recordTrace s head off) (recordArgs s head off count) ∧
    Cursor base calls 84 (recordArgs s head off count) := by
  let a := record0 s off
  let b := record1 s head off
  let c := record2 s head off
  have ca : Cursor base calls 81 a := by
    refine ⟨start.live, ?_, start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc, sitePC, BitVec.add_assoc]
    rfl
  have cb : Cursor base calls 82 b := by
    refine ⟨start.live, ?_, start.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc, sitePC, BitVec.add_assoc]
    rfl
  have cc : Cursor base calls 83 c := by
    refine ⟨start.live, ?_, start.image⟩
    change b.pc + 4#64 = _
    rw [cb.pc, sitePC, BitVec.add_assoc]
    rfl
  have ra : s.mem.canRead (s.readReg64 x19 + 208#64) 8 = true := header.symm ▸ ro
  have rc : c.mem.canRead (c.readReg64 x19 + 216#64) 8 = true := by
    change s.mem.canRead (s.readReg64 x19 + 216#64) 8 = true
    rw [header,rn]
  have first := Discv5.Action.ARM64.load_gpr base s 1 19 208#64 ra
  have second := Discv5.Action.ARM64.add_gpr base a .x1 x19 .x1
  have third := Discv5.Bucket.ARM64.add_imm base b .x1 .x1 200
  have last := Discv5.Action.ARM64.load_gpr base c 2 19 216#64 rc
  have f : s.mem.read64 (s.readReg64 (.gpr 19) + 208#64) = off := by rw [header,offset]
  have g : a.readReg64 x19 = head := header
  have k : c.mem.read64 (c.readReg64 (.gpr 19) + 216#64) = count := by
    change s.mem.read64 (s.readReg64 x19 + 216#64) = count
    rw [header,length]
  rw [f] at first
  rw [g] at second
  rw [k] at last
  constructor
  · exact start.more rel rfl first (ca.more rel rfl second
      (cb.more rel rfl third (cc.more rel rfl last (.done _))))
  · refine ⟨start.live, ?_, start.image⟩
    change c.pc + 4#64 = _
    rw [cc.pc, sitePC, BitVec.add_assoc]
    rfl

theorem record_abi (s : State) (head off count : Addr) :
    let t := recordArgs s head off count
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = head + off + 200#64 ∧
    t.readReg64 .x2 = count ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
