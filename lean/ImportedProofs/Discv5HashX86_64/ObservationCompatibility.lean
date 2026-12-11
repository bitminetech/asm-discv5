import Proofs.X86_64.Observations
import Models.X86SHA256Decode

namespace Crypto.X86_64
open X86

def form (write : Bool) (size : Size) : Operand → List AccessForm
  | .mem ea => [⟨write, ea, size.bytes⟩]
  | _ => []

def byte (bytes : Array UInt8) : ByteReader Nat := do
  let pos ← get
  let some value := bytes[pos]? | failure
  set (pos + 1)
  return value.toNat

def immediate (bytes : Array UInt8) (count : Nat) : ByteReader Val := do
  let mut v := 0
  for i in [:count] do
    v := v + (← byte bytes) * 256 ^ i
  return (BitVec.ofNat (8 * count) v).signExtend 64

private def reg (n : Nat) := GPR.ofIndex (Fin.ofNat 16 n)

structure Fields where
  ext : Nat
  r : GPR
  rm : Operand

def fields (bytes : Array UInt8) (rex : Nat) : ByteReader Fields := do
  let m ← byte bytes
  let mode := m / 64
  let ext := m / 8 % 8
  let r := reg (ext + (rex / 4 % 2) * 8)
  let rm := m % 8
  let b := rex % 2 * 8
  if mode == 3 then return ⟨ext, r, .reg (reg (rm + b))⟩
  if mode == 0 && rm == 5 then
    return ⟨ext, r, .mem { ripRel := true, disp := ← immediate bytes 4 }⟩
  let mut ea : Ea := { base := some (reg (rm + b)) }
  if rm == 4 then
    let sib ← byte bytes
    let idx := sib / 8 % 8 + rex / 2 % 2 * 8
    let scale := #[Scale.s1, .s2, .s4, .s8][sib / 64]!
    -- The no-base SIB form needs a mandatory disp32.
    guard (!(mode == 0 && sib % 8 == 5))
    ea := { base := some (reg (sib % 8 + b)), index := if idx == 4 then none else some (reg idx), scale }
  let disp ← immediate bytes (if mode == 1 then 1 else if mode == 2 then 4 else 0)
  return ⟨ext, r, .mem { ea with disp }⟩

end Crypto.X86_64
