import ImportedProofs.Secp256k1Verify.RISCV64.MulGeometry

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModMul (Modulus)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.PointLoad.RISCV64 (FieldEffect fieldRun fieldRead)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (field_replay nativeFieldCode)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def Site.mulAfter (site : Site) (u : CPU) := fieldRun .mul (site.calledState u)
def Site.mulTrace (site : Site) (u : CPU) :=
  observations site.path u ++ observations (nativeFieldCode .mul) (site.calledState u)

theorem Entry.multiply_child {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (site : Site) (mul : site.child = .mul) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset) (sp : u.reg 2 = s.reg 2 - 944#64)
    (orderPtr : u.reg 25 = s.pc + 0x1820#64)
    (table : Modulus (fieldRead (site.calledState u) 13).value
      ((site.calledState u).mem.read64 ((site.calledState u).reg 13 + 32#64)).toNat)
    (left : (fieldRead (site.calledState u) 11).value < (fieldRead (site.calledState u) 13).value)
    (right : (fieldRead (site.calledState u) 12).value < (fieldRead (site.calledState u) 13).value) :
    ∃ words, Replay (images s.pc) u (site.mulTrace u) (site.mulAfter u) ∧
      FieldEffect .mul (site.calledState u) (site.mulAfter u) words ∧
      (site.mulAfter u).pc = s.pc + BitVec.ofNat 64 (site.offset + 4) ∧
      (site.mulAfter u).reg 2 = u.reg 2 := by
  obtain ⟨enter, called⟩ := h.linked_child_entry site past pc
  let entry := site.calledState u
  have regions := site.mul_regions mul sp orderPtr called
  have through := past.append enter
  have even : (entry.reg 1).toNat % 2 = 0 := by
    rw [called.link]
    have base : s.pc.toNat % 2 = 0 := (h.executable .verify).align
    have delta : (BitVec.ofNat 64 (site.offset + 4)).toNat % 2 = 0 := by cases site <;> decide
    rw [BitVec.toNat_add]
    omega
  have resources := h.mul_resources site through regions left right even table
  have location : entry.pc = (liftImages s.pc).address .multiply := by
    rw [called.pc, mul]
    change s.pc + 0x1180#64 = s.pc + 0x750#64 + 0xa30#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨words, ran, effect⟩ := field_replay .mul location (loaded_lift (through.keeps_code h.loaded))
    (through.keeps_exec (h.executable (.lift .multiply))) resources.data resources.operands
  have run : Replay (images s.pc) u (site.mulTrace u) (site.mulAfter u) := enter.append (lift_replay ran)
  exact ⟨words, run, effect, effect.pc.trans called.link, effect.stack.trans called.stack⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
