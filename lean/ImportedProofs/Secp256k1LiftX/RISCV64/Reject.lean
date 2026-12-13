import ImportedProofs.Secp256k1LiftX.RISCV64.Arguments

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.PointLoad.RISCV64 (modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)

def started (s : CPU) := run setup (run enterCode s)
def tagged (s : CPU) := run tagCode (started s)

structure TagOutcome (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if recognizedTag (s.mem.read8 (s.reg 11)) then 0x38#64 else 0x2a8#64)
  input : t.reg 18 = s.reg 11
  result : t.reg 9 = s.reg 10
  modulus : t.reg 27 = s.pc + 0x1068#64
  stack : t.reg 2 = s.reg 2 - 304#64
  status : t.reg 10 = 5#64
  memory : t.mem = (run enterCode s).mem

attribute [local irreducible] Crypto.P256.ModPow.RISCV64.run

set_option maxHeartbeats 2600000 in
theorem tag_effect (s : CPU) (noAlias : 104 ≤ (s.reg 11 - savedBase s).toNat) :
    TagOutcome s (tagged s) := by
  let frame := run enterCode s
  have saved := enter_effect s
  have args := setup_effect frame
  obtain ⟨loc, _, status, sp, memory⟩ := tag_dispatch (started s)
  have input : (started s).reg 18 = s.reg 11 :=
    args.input.trans (saved.registers 11 (by decide))
  have before : (started s).pc = s.pc + 42#64 := by
    change (run setup frame).pc = _
    rw [args.pc, show frame.pc = _ from saved.pc, BitVec.add_assoc]
    rfl
  have octet : (started s).mem.read8 ((started s).reg 18) = s.mem.read8 (s.reg 11) := by
    rw [input]
    change (run setup frame).mem.read8 (s.reg 11) = _
    rw [args.memory]
    unfold Arm64.Memory.read8
    rw [saved.outside _ noAlias]
  refine ⟨?_, (tag_preserves _ 18 (by decide) (by decide) (by decide)).trans input, ?_, ?_,
    sp.trans (args.stack.trans saved.stack), status.trans args.status, memory.trans args.memory⟩
  · change (run tagCode (started s)).pc = _
    rw [loc, octet, before]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · exact (tag_preserves _ 9 (by decide) (by decide) (by decide)).trans
      (args.output.trans (saved.registers 10 (by decide)))
  · change (run tagCode (started s)).reg 27 = _
    rw [tag_preserves _ 27 (by decide) (by decide) (by decide)]
    change (run setup frame).reg 27 = _
    rw [args.modulus, show frame.pc = _ from saved.pc, BitVec.add_assoc]
    rfl

structure Rejected (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  result : out.reg 10 = 5#64
  memory : out.mem = (run enterCode s).mem

/-- The malformed tag returns through the native frame and writes only its stack save area. -/
theorem invalid_tag (s : CPU) (noAlias : 104 ≤ (s.reg 11 - savedBase s).toNat)
    (even : (s.reg 1).toNat % 2 = 0) (invalid : ¬ recognizedTag (s.mem.read8 (s.reg 11))) :
    (tagged s).pc = s.pc + 0x2a8#64 ∧ Rejected s (run leaveCode (tagged s)) := by
  have outcome := tag_effect s noAlias
  have ready := leave_effect s (tagged s) outcome.stack even (fun i => by
    rw [outcome.memory]
    exact (enter_effect s).saved i)
  exact ⟨by rw [outcome.pc, if_neg invalid], ready.pc, ready.stack, ready.restored,
    ready.result.trans outcome.status, ready.memory.trans outcome.memory⟩

def checked (s : CPU) : CPU := run coordinateCode (tagged s)

/-- An out-of-range coordinate takes the same restoring exit before any child call. -/
theorem invalid_range (s : CPU) (noAlias : 104 ≤ (s.reg 11 - savedBase s).toNat)
    (even : (s.reg 1).toNat % 2 = 0) (recognized : recognizedTag (s.mem.read8 (s.reg 11)))
    (range : ¬ (digestWords (tagged s).mem ((tagged s).reg 18 + 1#64)).value <
      (modulusWordsAt (tagged s)).value) :
    (checked s).pc = s.pc + 0x2a8#64 ∧ Rejected s (run leaveCode (checked s)) := by
  have tag := tag_effect s noAlias
  obtain ⟨loc, _, mem, result, sp, _, _, _⟩ := coordinate_dispatch (tagged s)
  have stacked : (checked s).reg 2 = s.reg 2 - 304#64 := sp.trans tag.stack
  have saved : (checked s).mem = (run enterCode s).mem := mem.trans tag.memory
  have ready := leave_effect s (checked s) stacked even (fun i => by
    rw [saved]
    exact (enter_effect s).saved i)
  refine ⟨?_, ready.pc, ready.stack, ready.restored, ready.result.trans result, ready.memory.trans saved⟩
  change (run coordinateCode (tagged s)).pc = _
  rw [loc, if_neg range, tag.pc, if_pos recognized, BitVec.add_assoc]
  rfl

end Discv5.Imported.Secp256k1LiftX.RISCV64
