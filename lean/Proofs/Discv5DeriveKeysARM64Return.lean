import Proofs.Discv5DeriveKeysARM64Geometry
import Proofs.Discv5DeriveKeysChild
import Proofs.Discv5DeriveKeysARM64SupplierSerial

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH

structure AfterECDH (s t : State) : Prop where
  pc : t.pc = s.pc + 0x5c#64
  stack : t.sp = frameSP s
  challenge : t.readReg64 .x21 = (buffers s).challenge
  ids : t.readReg64 .x22 = (buffers s).ids
  destination : t.readReg64 .x23 = (buffers s).keys
  accepted : t.readReg64 .x0 = 0 ↔ ecdhStatus (inputs s) = 0
  result : status (reference (inputs s)) = (if ecdhStatus (inputs s) = 0 then 0 else 2)
  payload : (reference (inputs s)).map encode = if ecdhStatus (inputs s) = 0 then
    some (material (inputs s) (secretAt t.mem (workspace s + 24#64))) else none
  outside : ∀ a, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains a →
    t.mem.cells a = s.mem.cells a
  live : t.status = .Running

variable {layout : LinkLayout} {s u t : State}

theorem AtECDH.childFrame (e : AtECDH layout s u) (h : Layout s)
    (call : Supplier.ARM64.Returned u t) :
    ChildFrame u.mem t.mem (Discv5.DeriveKeys.ARM64.stack s) 1312 1336 := by
  refine ⟨h.valid, (by change 1336 + 33 ≤ 2160; decide), by decide, ?_⟩
  intro a below outside
  rw [← e.stackSlice] at below
  rw [← e.outputSlice] at outside
  obtain ⟨pk,sk⟩ := Supplier.ARM64.arguments e h
  exact (call.agrees pk sk).2.2 a below (fun _ => outside)

theorem AtECDH.returned (e : AtECDH layout s u) (h : Layout s)
    (call : Supplier.ARM64.Returned u t) :
    AfterECDH s t ∧ Retains u.mem t.mem (workspace s) 0 24 ∧
      Retains u.mem t.mem (frameSP s) 752 848 := by
  have changed := e.childFrame h call
  have keep := call.registers
  obtain ⟨pk,sk⟩ := Supplier.ARM64.arguments e h
  obtain ⟨rc,shared,_⟩ := call.agrees pk sk
  have answer := derived_octets shared
  rw [e.out] at answer
  refine ⟨⟨call.pc.trans e.link, ?_, ?_, ?_, ?_, ?_, answer.1, answer.2,
    fun a away => (changed.outside a away).trans (e.outside a away), call.live⟩, ?_, ?_⟩
  · exact call.stack.trans e.stack
  · exact Eq.trans (show t.readReg64 .x21 = u.readReg64 .x21 from keep ⟨4, by decide⟩) e.challenge
  · exact Eq.trans (show t.readReg64 .x22 = u.readReg64 .x22 from keep ⟨5, by decide⟩) e.ids
  · exact Eq.trans (show t.readReg64 .x23 = u.readReg64 .x23 from keep ⟨6, by decide⟩) e.destination
  · rw [rc]
    exact status_zero _
  · exact changed.keeps _ 1312 0 24 (by
      change workspace s = frameSP s - 1312#64 + BitVec.ofNat 64 1312
      unfold workspace
      bv_omega) (by decide) (by change 1312 + 24 ≤ 2160; decide) (by decide)
  · exact changed.keeps _ 1312 752 848 (by
      change frameSP s = frameSP s - 1312#64 + BitVec.ofNat 64 1312
      bv_omega) (by decide) (by change 1312 + 848 ≤ 2160; decide) (by decide)

end Discv5.DeriveKeys.ARM64
