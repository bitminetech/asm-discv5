import Proofs.Discv5DeriveKeysRISCV64Geometry
import Proofs.Discv5DeriveKeysChild

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH

structure AfterECDH (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x4c#64
  stack : t.reg 2 = frameSP s
  challenge : t.reg 19 = (buffers s).challenge
  ids : t.reg 20 = (buffers s).ids
  destination : t.reg 21 = (buffers s).keys
  accepted : t.reg 10 = 0 ↔ ecdhStatus (inputs s) = 0
  result : status (reference (inputs s)) = (if ecdhStatus (inputs s) = 0 then 0 else 2)
  payload : (reference (inputs s)).map encode = if ecdhStatus (inputs s) = 0 then
    some (material (inputs s) (secretAt t.mem (workspace s + 24#64))) else none
  outside : ∀ a, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains a →
    t.mem.cells a = s.mem.cells a

variable {layout : LinkLayout} {s u t : CPU} {events : List (List Crypto.RISCV64.Access)}

theorem AtECDH.childFrame (e : AtECDH layout s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.RISCV64.Call u t events (inputs s)) :
    ChildFrame u.mem t.mem (Discv5.DeriveKeys.RISCV64.stack s) 1392 1528 := by
  refine ⟨h.valid, (by change 1528 + 33 ≤ 2256; decide), by decide, ?_⟩
  intro a below outside
  rw [← e.stackSlice] at below
  rw [← e.outputSlice] at outside
  exact call.result.frame a below (fun _ => outside)

theorem AtECDH.returned (e : AtECDH layout s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.RISCV64.Call u t events (inputs s)) :
    AfterECDH s t ∧ Retains u.mem t.mem (workspace s) 0 24 ∧
      Retains u.mem t.mem (frameSP s) 0 104 := by
  have changed := e.childFrame h call
  have keep := call.result.registers
  have answer := call.derive
  rw [e.out] at answer
  refine ⟨⟨call.result.pc.trans e.link, ?_, ?_, ?_, ?_, ?_, answer.1, answer.2,
    fun a away => (changed.outside a away).trans (e.outside a away)⟩, ?_, ?_⟩
  · exact call.result.stack.trans e.stack
  · exact Eq.trans (show t.reg 19 = u.reg 19 from keep ⟨4, by decide⟩) e.challenge
  · exact Eq.trans (show t.reg 20 = u.reg 20 from keep ⟨5, by decide⟩) e.ids
  · exact Eq.trans (show t.reg 21 = u.reg 21 from keep ⟨6, by decide⟩) e.destination
  · rw [call.result.status]
    exact status_zero _
  · exact changed.keeps _ 1504 0 24 (by
      change workspace s = frameSP s - 1392#64 + BitVec.ofNat 64 1504
      unfold workspace
      bv_omega) (by decide) (by change 1504 + 24 ≤ 2256; decide) (by decide)
  · exact changed.keeps _ 1392 0 104 (by
      change frameSP s = frameSP s - 1392#64 + BitVec.ofNat 64 1392
      bv_omega) (by decide) (by change 1392 + 104 ≤ 2256; decide) (by decide)

end Discv5.DeriveKeys.RISCV64
