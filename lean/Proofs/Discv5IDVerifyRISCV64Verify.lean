import Proofs.Discv5IDVerifyRISCV64Call
import ImportedProofs.Secp256k1Verify.RISCV64.UserComplete

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform)
open Discv5.Imported.Secp256k1Verify.RISCV64 (VerifyCall CallableEntry CurveConstants
  NativeRun UserResult Environment acceptedBound scope)

def verifierEntry (linked : LinkLayout) (base : Addr) (parent : CPU) : CPU :=
  Edge.verify.entryState linked base parent

def verifierCall (linked : LinkLayout) (base : Addr) (parent : CPU)
    (layout : TranslatedMemory) (ordinary : Addr → Prop) (m : RegisterMachine)
    (loaded : CallableEntry (verifierEntry linked base parent))
    (covered : ∀ p, layout.observed p ↔ (scope (verifierEntry linked base parent)).protected p)
    (platform : PeerPlatform layout ordinary m (verifierEntry linked base parent))
    (view : VirtualState layout m (verifierEntry linked base parent))
    (curve : CurveConstants (verifierEntry linked base parent)) :
    VerifyCall (base + Edge.verify.targetOffset linked) where
  cpu := verifierEntry linked base parent
  pc := rfl
  entry := loaded
  layout := layout
  ordinary := ordinary
  machine := m
  covered := covered
  platform := platform
  view := view
  constants := curve

theorem verified_return {linked : LinkLayout} {base : Addr} {parent : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (loaded : CallableEntry (verifierEntry linked base parent))
    (covered : ∀ p, layout.observed p ↔ (scope (verifierEntry linked base parent)).protected p)
    (platform : PeerPlatform layout ordinary m (verifierEntry linked base parent))
    (view : VirtualState layout m (verifierEntry linked base parent))
    (curve : CurveConstants (verifierEntry linked base parent))
    (pc : parent.pc = base + 0x70#64)
    (env : Environment (verifierCall linked base parent layout ordinary m loaded covered platform view curve).toCall) :
    let call := verifierCall linked base parent layout ordinary m loaded covered platform view curve
    ∃ out events, NativeRun call.toCall env events out ∧ UserResult call.cpu out ∧
      out.pc = base + 0x74#64 ∧ out.reg 2 = parent.reg 2 ∧ events.length ≤ acceptedBound := by
  let call := verifierCall linked base parent layout ordinary m loaded covered platform view curve
  obtain ⟨out, events, native, result, budget, _⟩ := call.completed env
  have resume : call.cpu.reg 1 = base + 0x74#64 := by
    change (parent.put 1 (parent.advance 4).pc).reg 1 = _
    simp [CPU.put, CPU.reg, CPU.advance, pc, BitVec.add_assoc]
  have stack : call.cpu.reg 2 = parent.reg 2 := by
    change (parent.put 1 (parent.advance 4).pc).reg 2 = _
    simp [CPU.put, CPU.reg]
  exact ⟨out, events, native, result, result.result.pc.trans resume, result.result.sp.trans stack, budget⟩

end Discv5.IDVerify.RISCV64
