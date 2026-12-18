import Proofs.Discv5DeriveKeysX86_64Geometry
import Proofs.Discv5DeriveKeysChild

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH

structure AfterECDH (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x4a#64
  stack : t.regs.get .rsp = frameSP s
  challenge : t.regs.get .r12 = (buffers s).challenge
  ids : t.regs.get .r13 = (buffers s).ids
  destination : t.regs.get .r14 = (buffers s).keys
  accepted : t.regs.get .rax = 0 ↔ ecdhStatus (inputs s) = 0
  result : status (reference (inputs s)) = (if ecdhStatus (inputs s) = 0 then 0 else 2)
  payload : (reference (inputs s)).map encode = if ecdhStatus (inputs s) = 0 then
    some (material (inputs s) (secretAt (byteView t.mem) (workspace s + 24#64))) else none
  outside : ∀ a, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains a →
    (byteView t.mem).cells a = (byteView s.mem).cells a
  live : t.ms = none

variable {layout : LinkLayout} {s u t : Cpu} {auth : Crypto.Baseline.Authority} {events : List Crypto.X86_64.Event}

theorem AtECDH.childFrame (e : AtECDH layout s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.X86_64.Call u t auth events (inputs s)) :
    ChildFrame (byteView u.mem) (byteView t.mem) (Discv5.DeriveKeys.X86_64.stack s) 1264 1296 := by
  refine ⟨h.valid, (by change 1296 + 33 ≤ 2088; decide), by decide, ?_⟩
  intro a below outside
  rw [← e.stackSlice] at below
  rw [← e.outputSlice] at outside
  have eq := call.result.frame a below (fun _ => outside)
  simp [byteView, Arm64.Memory.ofFn, eq]

theorem AtECDH.returned (e : AtECDH layout s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.X86_64.Call u t auth events (inputs s)) :
    AfterECDH s t ∧ Retains (byteView u.mem) (byteView t.mem) (workspace s) 0 24 ∧
      Retains (byteView u.mem) (byteView t.mem) (frameSP s) 760 816 := by
  have changed := e.childFrame h call
  have keep := call.result.registers
  have answer := call.derive
  rw [e.out] at answer
  refine ⟨⟨call.result.pc.trans e.link, ?_, ?_, ?_, ?_, ?_, answer.1, answer.2,
    fun a away => (changed.outside a away).trans (e.outside a away), call.result.live⟩, ?_, ?_⟩
  · rw [call.result.stack, e.stack]; bv_omega
  · exact Eq.trans (show t.regs.get .r12 = u.regs.get .r12 from keep ⟨2, by decide⟩) e.challenge
  · exact Eq.trans (show t.regs.get .r13 = u.regs.get .r13 from keep ⟨3, by decide⟩) e.ids
  · exact Eq.trans (show t.regs.get .r14 = u.regs.get .r14 from keep ⟨4, by decide⟩) e.destination
  · rw [call.result.status]
    exact status_zero _
  · exact changed.keeps _ 1272 0 24 (by
      change workspace s = frameSP s - 1272#64 + BitVec.ofNat 64 1272
      unfold workspace
      bv_omega) (by decide) (by change 1272 + 24 ≤ 2088; decide) (by decide)
  · exact changed.keeps _ 1272 760 816 (by
      change frameSP s = frameSP s - 1272#64 + BitVec.ofNat 64 1272
      bv_omega) (by decide) (by change 1272 + 816 ≤ 2088; decide) (by decide)

end Discv5.DeriveKeys.X86_64
