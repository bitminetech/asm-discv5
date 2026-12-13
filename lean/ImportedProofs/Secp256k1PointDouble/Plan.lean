import ImportedProofs.Secp256k1PointDouble.Projective

namespace Discv5.Imported.Secp256k1PointDouble

inductive Slot where
  | x | y | z | t0 | t1 | t2 | x3 | y3 | z3
  deriving DecidableEq

def Slot.offset : Slot → Nat
  | .x => 0
  | .y => 32
  | .z => 64
  | .t0 => 96
  | .t1 => 128
  | .t2 => 160
  | .x3 => 192
  | .y3 => 224
  | .z3 => 256

inductive Operand where
  | localSlot (slot : Slot)
  | b3

inductive Operation where
  | add | sub | mul

structure Stage where
  operation : Operation
  result : Slot
  left : Operand
  right : Operand

def stages : List Stage :=
  let r := Operand.localSlot
  [.mk .mul .t0 (r .y) (r .y),
   .mk .add .z3 (r .t0) (r .t0),
   .mk .add .z3 (r .z3) (r .z3),
   .mk .add .z3 (r .z3) (r .z3),
   .mk .mul .t1 (r .y) (r .z),
   .mk .mul .t2 (r .z) (r .z),
   .mk .mul .t2 .b3 (r .t2),
   .mk .mul .x3 (r .t2) (r .z3),
   .mk .add .y3 (r .t0) (r .t2),
   .mk .mul .z3 (r .t1) (r .z3),
   .mk .add .t1 (r .t2) (r .t2),
   .mk .add .t2 (r .t1) (r .t2),
   .mk .sub .t0 (r .t0) (r .t2),
   .mk .mul .y3 (r .t0) (r .y3),
   .mk .add .y3 (r .x3) (r .y3),
   .mk .mul .t1 (r .x) (r .y),
   .mk .mul .x3 (r .t0) (r .t1),
   .mk .add .x3 (r .x3) (r .x3)]

variable {F : Type} [CommRing F]

def Operand.read (current : Slot → F) : Operand → F
  | .localSlot slot => current slot
  | .b3 => 21

def Operation.eval : Operation → F → F → F
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def Stage.apply (current : Slot → F) (stage : Stage) : Slot → F :=
  fun slot => if slot = stage.result then
    stage.operation.eval (stage.left.read current) (stage.right.read current)
  else current slot

def initial (p : Point F) : Slot → F
  | .x => p.x
  | .y => p.y
  | .z => p.z
  | _ => 0

def calculate (p : Point F) : Point F :=
  let out := stages.foldl Stage.apply (initial p)
  ⟨out .x3, out .y3, out .z3⟩

theorem calculate_formula {F : Type} [Field F] (p : Point F) : calculate p = formula p := by
  let yy := p.y * p.y
  let twice := yy + yy
  let four := twice + twice
  let eight := four + four
  let bz := (21 : F) * (p.z * p.z)
  let byz := bz + bz + bz
  let left := yy - byz
  let x := left * (p.x * p.y)
  change Point.mk (x + x) (bz * eight + left * (yy + bz)) ((p.y * p.z) * eight) =
    formula p
  unfold formula x left byz bz eight four twice yy
  congr 1 <;> ring

end Discv5.Imported.Secp256k1PointDouble
