import ImportedProofs.Secp256k1PointMul.X86_64.ChildGeometry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointDouble (prime)

set_option maxRecDepth 16384

structure Shared {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  image : ∀ i, loaded (imageBytes i) (imageAddress base i) s
  modulusValue : ValueAt s.mem (modulus base).base = prime
  inverse : s.mem.readSize .q ((modulus base).base + 32#64) = 0xd838091dd2253531
  one : ValueAt s.mem ((modulus base).base + 40#64) = 0x1000003d1
  coefficient : ValueAt s.mem (b3 base).base = 0x1500005025

theorem Shared.entry {base : Val} (inv : Invocation base) : Shared inv inv.cpu :=
  ⟨inv.image, inv.modulusValue, inv.inverseValue, inv.oneValue, inv.b3Value⟩

theorem borrow_frame {base : Val} {inv : Invocation base} {s t : Cpu} {events}
    (run : LinkedReplay (familyAt base) inv.authority s events t) {r : Region}
    (stackApart : (stack inv.cpu).Disjoint r) (outputApart : (destination inv.cpu).Disjoint r) :
    ∀ p, r.Contains p → t.mem.read p = s.mem.read p := by
  intro p hit
  apply run.keeps_unwritable
  intro write
  rcases inv.permissions.write p write with onStack | inOutput
  · exact stackApart p ⟨onStack, hit⟩
  · exact outputApart p ⟨inOutput, hit⟩

theorem readWord_agree {s t : Cpu} {r : Region} (valid : r.Valid) (off : Nat) (fits : off + 8 ≤ r.bytes)
    (same : ∀ p, r.Contains p → t.mem.read p = s.mem.read p) :
    t.mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  apply same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem Shared.progress {base : Val} {inv : Invocation base} {s t : Cpu}
    {events} (facts : Shared inv s)
    (run : LinkedReplay (familyAt base) inv.authority s events t) : Shared inv t := by
  have field := borrow_frame run inv.stackModulus inv.outputModulus
  have coefficient := borrow_frame run inv.stackB3 inv.outputB3
  refine ⟨fun i => run.keeps_code (inv.code i) (facts.image i), ?_, ?_, ?_, ?_⟩
  · have fixed := Secp256k1PointAdd.X86_64.read_value_agree inv.modulusValid 0
      (by decide : 0 + 32 ≤ 72) field
    rw [BitVec.add_zero] at fixed
    exact fixed.trans facts.modulusValue
  · exact (readWord_agree inv.modulusValid 32 (by decide : 32 + 8 ≤ 72) field).trans facts.inverse
  · exact (Secp256k1PointAdd.X86_64.read_value_agree inv.modulusValid 40
      (by decide : 40 + 32 ≤ 72) field).trans facts.one
  · have fixed := Secp256k1PointAdd.X86_64.read_value_agree inv.b3Valid 0
      (by decide : 0 + 32 ≤ 32) coefficient
    rw [BitVec.add_zero] at fixed
    exact fixed.trans facts.coefficient

theorem canonical_image_start {base : Val} (inv : Invocation base) (i : Image)
    (nonempty : 0 < byteLength (imageBytes i)) : canonical (imageAddress base i) = true := by
  have granted := (inv.code i).code 0 nonempty
  simpa only [BitVec.add_zero] using granted.1

end Discv5.Imported.Secp256k1PointMul.X86_64
