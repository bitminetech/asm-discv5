import ImportedProofs.Secp256k1PointDouble.Field

namespace Discv5.Imported.Secp256k1PointAdd

open Secp256k1PointDouble (Point)
export Secp256k1PointDouble (Operation)

/-- Field slots of the private point-addition frame. -/
inductive Slot where
  | x1 | y1 | z1 | x2 | y2 | z2 | t0 | t1 | t2 | t3 | t4 | x3 | y3 | z3
  deriving DecidableEq

def Slot.offset : Slot → Nat
  | .x1 => 0
  | .y1 => 32
  | .z1 => 64
  | .x2 => 96
  | .y2 => 128
  | .z2 => 160
  | .t0 => 192
  | .t1 => 224
  | .t2 => 256
  | .t3 => 288
  | .t4 => 320
  | .x3 => 352
  | .y3 => 384
  | .z3 => 416

inductive Operand where
  | localSlot (slot : Slot)
  | b3

structure Stage where
  operation : Operation
  result : Slot
  left : Operand
  right : Operand

def stages : List Stage :=
  let r := Operand.localSlot
  [.mk .mul .t0 (r .x1) (r .x2),
   .mk .mul .t1 (r .y1) (r .y2),
   .mk .mul .t2 (r .z1) (r .z2),
   .mk .add .t3 (r .x1) (r .y1),
   .mk .add .t4 (r .x2) (r .y2),
   .mk .mul .t3 (r .t3) (r .t4),
   .mk .add .t4 (r .t0) (r .t1),
   .mk .sub .t3 (r .t3) (r .t4),
   .mk .add .t4 (r .y1) (r .z1),
   .mk .add .x3 (r .y2) (r .z2),
   .mk .mul .t4 (r .t4) (r .x3),
   .mk .add .x3 (r .t1) (r .t2),
   .mk .sub .t4 (r .t4) (r .x3),
   .mk .add .x3 (r .x1) (r .z1),
   .mk .add .y3 (r .x2) (r .z2),
   .mk .mul .x3 (r .x3) (r .y3),
   .mk .add .y3 (r .t0) (r .t2),
   .mk .sub .y3 (r .x3) (r .y3),
   .mk .add .x3 (r .t0) (r .t0),
   .mk .add .t0 (r .x3) (r .t0),
   .mk .mul .t2 .b3 (r .t2),
   .mk .add .z3 (r .t1) (r .t2),
   .mk .sub .t1 (r .t1) (r .t2),
   .mk .mul .y3 .b3 (r .y3),
   .mk .mul .x3 (r .t4) (r .y3),
   .mk .mul .t2 (r .t3) (r .t1),
   .mk .sub .x3 (r .t2) (r .x3),
   .mk .mul .y3 (r .y3) (r .t0),
   .mk .mul .t1 (r .t1) (r .z3),
   .mk .add .y3 (r .t1) (r .y3),
   .mk .mul .t0 (r .t0) (r .t3),
   .mk .mul .z3 (r .z3) (r .t4),
   .mk .add .z3 (r .z3) (r .t0)]

variable {F : Type} [CommRing F]

def Operand.read (current : Slot → F) : Operand → F
  | .localSlot slot => current slot
  | .b3 => 21

def Stage.apply (current : Slot → F) (stage : Stage) : Slot → F :=
  fun slot => if slot = stage.result then
    stage.operation.eval (stage.left.read current) (stage.right.read current)
  else current slot

def initial (p q : Point F) : Slot → F
  | .x1 => p.x
  | .y1 => p.y
  | .z1 => p.z
  | .x2 => q.x
  | .y2 => q.y
  | .z2 => q.z
  | _ => 0

def calculate (p q : Point F) : Point F :=
  let out := stages.foldl Stage.apply (initial p q)
  ⟨out .x3, out .y3, out .z3⟩

end Discv5.Imported.Secp256k1PointAdd
