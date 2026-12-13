import ImportedProofs.Secp256k1Verify.X86_64.MulGeometry
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay
import ImportedProofs.Secp256k1LiftX.X86_64.Children

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldRun fieldRead leafTrace mul_field_effect mul_inputs)
open Discv5.Imported.Secp256k1LiftX.X86_64 (field_replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def Site.mulAfter (site : Site) (u : Cpu) := fieldRun .mul (site.calledState u)
def Site.mulTrace (site : Site) (u : Cpu) := site.trace u ++ leafTrace .mul (site.calledState u)

theorem Entry.multiply_child {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (site : Site) (mul : site.child = .mul) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (orderPtr : u.regs.get .r15 = s.rip + 0x1830#64)
    (table : Modulus (fieldRead (site.calledState u) .rcx).value
      ((site.calledState u).mem.readSize .q ((site.calledState u).regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead (site.calledState u) .rdx).value < (fieldRead (site.calledState u) .rcx).value) :
    ∃ words, LinkedReplay (fullFamily s.rip) a u (site.mulTrace u) (site.mulAfter u) ∧
      FieldEffect .mul (site.calledState u) (site.mulAfter u) words ∧
      (site.mulAfter u).rip = s.rip + BitVec.ofNat 64 (site.offset + 5) ∧
      (site.mulAfter u).regs.get .rsp = u.regs.get .rsp ∧
      Crypto.P256.ModMul.X86_64.InputValues (site.calledState u) := by
  have wrap := h.executable .verify
  obtain ⟨enter, ready, atEntry, registers, memory, still⟩ :=
    h.linked_child_entry site pc live sp (past.keeps_code wrap (h.code .verify))
  let called := site.calledState u
  have regions := site.mul_regions mul sp orderPtr ready registers
  have rights := h.mul_windows site mul regions
  have frame := h.mul_footprints site mul regions
  have childSP : called.regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [show called.regs = _ from registers, Regs.get_set_same]
  have link : called.mem.readSize .q (called.regs.get .rsp) =
      s.rip + BitVec.ofNat 64 (site.offset + 5) := by
    rw [show called.mem = _ from memory, childSP, read64_write64]
  have canonicalLink : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [link]
    exact h.near _ (by cases site <;> decide)
  have ⟨words, effect⟩ := mul_field_effect called frame still canonicalLink table right
  have inputs := mul_inputs called frame still table right
  have data := rights.grants .mul (fun _ => inputs) effect.live
  have canonicalEntry : called.rip = (family s.rip).address (.lift .multiply) := by
    rw [show called.rip = _ from atEntry, mul]
    change s.rip + 0x1330#64 = s.rip + 0x470#64 + 0xec0#64
    rw [BitVec.add_assoc]
    rfl
  let code := h.executable (.lift .multiply)
  have retained := (past.append (widen_replay enter)).keeps_code code (h.code (.lift .multiply))
  have child := field_replay .mul canonicalEntry retained ⟨code.code, code.separate⟩ data effect.live
  have run : LinkedReplay (fullFamily s.rip) a u (site.mulTrace u) (site.mulAfter u) :=
    (widen_replay enter).append (widen_replay (lift_replay child))
  refine ⟨words, run, effect, effect.pc.trans link, ?_, inputs⟩
  rw [show (site.mulAfter u).regs.get .rsp = _ from effect.stack, childSP, BitVec.sub_add_cancel]

end Discv5.Imported.Secp256k1Verify.X86_64
