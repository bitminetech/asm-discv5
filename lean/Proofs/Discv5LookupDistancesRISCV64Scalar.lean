import Proofs.Discv5LookupDistancesRISCV64Prologue

namespace Discv5.LookupDistances.RISCV64

open Discv5.Baseline LeanRV64D LeanRV64D.Functions

inductive ScalarReg
  | zero | t0 | t1 | s1 | a0 | a1 | a7 | s2 | s3 | s4
  deriving DecidableEq

def ScalarReg.number : ScalarReg → BitVec 5
  | .zero => 0 | .t0 => 5 | .t1 => 6 | .s1 => 9 | .a0 => 10
  | .a1 => 11 | .a7 => 17 | .s2 => 18 | .s3 => 19 | .s4 => 20

def ScalarReg.regidx (reg : ScalarReg) : regidx := .Regidx reg.number

def ScalarReg.machineRead (reg : ScalarReg) (s : LogDistance.RISCV64.Machine) : Option Address :=
  match reg with
  | .zero => some 0
  | .t0 => s.regs.get? .x5 | .t1 => s.regs.get? .x6 | .s1 => s.regs.get? .x9
  | .a0 => s.regs.get? .x10 | .a1 => s.regs.get? .x11 | .a7 => s.regs.get? .x17
  | .s2 => s.regs.get? .x18 | .s3 => s.regs.get? .x19 | .s4 => s.regs.get? .x20

structure ScalarState where
  pc : Nat
  get : ScalarReg → Option Address

def scalarStart (distance : Nat) : ScalarState :=
  ⟨32, fun reg => if reg = .zero then some 0 else
    if reg = .a0 then some (BitVec.ofNat 64 distance) else none⟩

def ScalarState.advance (s : ScalarState) (pc : Nat) : ScalarState := {s with pc}

def ScalarState.write (s : ScalarState) (pc : Nat) (dst : ScalarReg) (value : Address) : ScalarState :=
  ⟨pc, fun reg => if reg = dst then some value else s.get reg⟩

inductive ScalarInstruction
  | addImmediate (dst src : ScalarReg) (value : BitVec 12)
  | move (dst src : ScalarReg)
  | binary (dst left right : ScalarReg) (action : rop)
  | shiftImmediate (dst src : ScalarReg) (shift : BitVec 6)
  | branch (left right : ScalarReg) (condition : bop) (target : Nat)
  | jump (target : Nat)

def binaryValue (action : rop) (x y : Address) : Option Address :=
  match action with
  | .ADD => some (x + y)
  | .SUB => some (x - y)
  | .OR => some (x ||| y)
  | .SLL => some (Sail.shift_bits_left x (Sail.BitVec.extractLsb y 5 0))
  | _ => none

def branchTaken (condition : bop) (x y : Address) : Option Bool :=
  match condition with
  | .BGEU => some (zopz0zKzJ_u x y)
  | .BLTU => some (zopz0zI_u x y)
  | .BGE => some (zopz0zKzJ_s x y)
  | _ => none

def immediateShift (word : Address) (shift : BitVec 6) : Address :=
  Sail.shift_bits_left word (Sail.BitVec.extractLsb shift 5 0)

def ScalarInstruction.apply (inst : ScalarInstruction) (s : ScalarState) (next : Nat) : Option ScalarState :=
  match inst with
  | .addImmediate dst src value =>
    (s.get src).map (fun word => s.write next dst (word + value.signExtend 64))
  | .move dst src => (s.get src).map (s.write next dst)
  | .binary dst left right action => do
    let x ← s.get left
    let y ← s.get right
    let result ← binaryValue action x y
    pure (s.write next dst result)
  | .shiftImmediate dst src shift =>
    (s.get src).map (fun (word : Address) => s.write next dst (immediateShift word shift))
  | .branch left right condition target => do
    let x ← s.get left
    let y ← s.get right
    let take ← branchTaken condition x y
    pure (s.advance (if take then target else next))
  | .jump target => some (s.advance target)

/-- The arithmetic instructions following the linked log-distance call. -/
def scalarSites : List (Fin 55 × Nat × ScalarInstruction) :=
  [⟨15, 34, .move .s1 .a0⟩,
   ⟨16, 36, .move .s2 .a0⟩,
   ⟨17, 38, .addImmediate .s3 .zero 1⟩,
   ⟨18, 40, .addImmediate .s4 .zero 1⟩,
   ⟨19, 42, .addImmediate .a7 .zero 3⟩,
   ⟨20, 46, .branch .s3 .a7 .BGEU 104⟩,
   ⟨21, 50, .binary .t0 .s1 .s4 .ADD⟩,
   ⟨22, 54, .addImmediate .a7 .zero 256⟩,
   ⟨23, 58, .branch .a7 .t0 .BLTU 72⟩,
   ⟨24, 62, .shiftImmediate .t1 .s3 4⟩,
   ⟨25, 66, .binary .t0 .t0 .t1 .SLL⟩,
   ⟨26, 70, .binary .s2 .s2 .t0 .OR⟩,
   ⟨27, 72, .addImmediate .s3 .s3 1⟩,
   ⟨28, 74, .addImmediate .a7 .zero 3⟩,
   ⟨29, 78, .branch .s3 .a7 .BGEU 104⟩,
   ⟨30, 82, .binary .t0 .s1 .s4 .SUB⟩,
   ⟨31, 86, .branch .zero .t0 .BGE 100⟩,
   ⟨32, 90, .shiftImmediate .t1 .s3 4⟩,
   ⟨33, 94, .binary .t0 .t0 .t1 .SLL⟩,
   ⟨34, 98, .binary .s2 .s2 .t0 .OR⟩,
   ⟨35, 100, .addImmediate .s3 .s3 1⟩,
   ⟨36, 102, .addImmediate .s4 .s4 1⟩,
   ⟨37, 104, .jump 40⟩,
   ⟨38, 106, .move .a0 .s2⟩,
   ⟨39, 108, .move .a1 .s3⟩]

def scalarAt (pc : Nat) : Option (Fin 55 × Nat × ScalarInstruction) :=
  scalarSites.find? (fun (index, _, _) => (siteAt index).offset = pc)

def scalarRun : Nat → ScalarState → Option (ScalarState × List (Fin 55))
  | 0, _ => none
  | fuel + 1, s => do
    if s.pc = 108 then
      some (s, [])
    else
      let (index, next, inst) ← scalarAt s.pc
      let continued ← inst.apply s next
      let (result, trace) ← scalarRun fuel continued
      some (result, index :: trace)

def scalarResult (distance : Nat) : Option (Address × Address) := do
  let (state, _) ← scalarRun 48 (scalarStart distance)
  let packed ← state.get .a0
  let count ← state.get .a1
  pure (packed, count)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem scalar_result_finite (d : Fin 257) :
    scalarResult d.val =
      some (Discv5.LookupDistances.pack (Discv5.LookupDistances.distances d.val),
        BitVec.ofNat 64 (Discv5.LookupDistances.distances d.val).length) := by
  revert d
  decide +kernel

end Discv5.LookupDistances.RISCV64
