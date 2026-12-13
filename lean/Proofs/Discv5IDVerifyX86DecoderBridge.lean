import Proofs.X86_64.Observations
import Models.X86SHA256Decode

namespace Crypto.X86_64
open X86

/-! The declarations below are the exact decoder from
`ImportedProofs.Discv5HashX86_64.ObservationCompatibility`, with the namespace
changed so the independently pinned verifier decoder can be imported alongside it.
The original source SHA-256 is
`32c824c05454139c9a7d55390ccdefc67adbd1ffd3cffc1ffd8de8f2d2def89f`. -/
namespace LegacyHashDecoder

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

end LegacyHashDecoder


open X86

theorem bridge_form (w : Bool) (s : Size) (o : Operand) :
    form w s o = LegacyHashDecoder.form w s o := by cases o <;> rfl

theorem bridge_byte (b : Array UInt8) : byte b = LegacyHashDecoder.byte b := rfl
theorem bridge_immediate (b : Array UInt8) (n : Nat) :
    immediate b n = LegacyHashDecoder.immediate b n := rfl

private def normalize (x : LegacyHashDecoder.Fields) : Fields := ⟨x.ext, x.r, x.rm⟩

theorem bridge_fields (b : Array UInt8) (rex : Nat) (pos : Nat) :
    (fields b rex).run pos = ((LegacyHashDecoder.fields b rex).run pos).map
      (fun (x, p) => (normalize x, p)) := by
  unfold fields LegacyHashDecoder.fields
  simp only [← bridge_byte, ← bridge_immediate, StateT.run, bind, pure, StateT.bind, Option.bind, Option.map,
    guard, Alternative.failure]
  cases read : byte b pos with
  | none => rfl
  | some pair =>
    obtain ⟨m, start⟩ := pair
    by_cases register : (m / 64 == 3) = true
    · simp only [register, if_true, StateT.pure, pure, normalize]
      rfl
    · simp only [register, Bool.false_eq_true, if_false]
      by_cases rip : (m / 64 == 0 && m % 8 == 5) = true
      · simp only [StateT.bind, StateT.pure, bind, Option.bind, pure, rip, if_true]
        cases immediate b 4 start <;> rfl
      · simp only [StateT.bind, StateT.pure, bind, Option.bind, pure, rip, Bool.false_eq_true, if_false]
        by_cases sib : (m % 8 == 4) = true
        · simp only [sib, if_true, StateT.bind, StateT.pure, pure, bind, Option.bind]
          cases readSib : byte b start with
          | none => rfl
          | some pair =>
            obtain ⟨index, atDisp⟩ := pair
            by_cases enabled : (!(m / 64 == 0 && index % 8 == 5)) = true
            · simp only [enabled, if_true, StateT.pure, pure]
              cases immediate b (if (m / 64 == 1) = true then 1 else if (m / 64 == 2) = true then 4 else 0) atDisp <;> rfl
            · simp only [enabled, Bool.false_eq_true, if_false, StateT.failure]
        · simp only [sib, Bool.false_eq_true, if_false, StateT.bind, StateT.pure, bind, Option.bind, pure]
          cases immediate b (if (m / 64 == 1) = true then 1 else if (m / 64 == 2) = true then 4 else 0) start <;> rfl
end Crypto.X86_64
