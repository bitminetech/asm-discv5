import ImportedProofs.Secp256k1Sign.RecordChangeEventFrame
import ImportedProofs.Secp256k1Sign.RecordChangeSaveARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded


variable {s t : State} {tr : List Observation} {req : Request}

theorem Saved.registers (g : SaveGrant s) (h : Saved s t tr) :
    t.status = .Running ∧ t.sp = s.sp - 96 ∧ t.readReg64 .x28 = s.readReg64 .x0 ∧
    t.readReg64 .x19 = s.readReg64 .x1 ∧ t.readReg64 .x20 = rootPtr s ∧
    t.readReg64 .x21 = tmpPtr s := by
  have init := open_frame s g.frame g.header
  have header : (frameMem s 96).read64 (s.readReg64 .x0 + 8) = rootPtr s :=
    read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ 12 _ (g.offHeader j))
  have stack : t.sp = (saveCall s).sp := by
    have eq := congrArg State.sp h.2.2.1
    exact eq
  have frame : (saveCall s).sp = s.sp - 96 := (at_save g).stack
  have regs := h.2.2.1
  rw [saveCall,call_effect .save s.pc _ init.pc] at regs
  have nv (i : BitVec 5) (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 28) :
      t.readReg64 (.gpr i) = (runDecoded prepare s).readReg64 (.gpr i) := by
    have eq := congrArg (fun q : State => q.readReg64 (.gpr i)) regs
    have ne : i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 ∧ i ≠ 3#5 ∧ i ≠ 30#5 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intro bad <;> subst i <;> simp at lo hi
    simpa [kept,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
      Reg.lr,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2] using eq
  refine ⟨?_,stack.trans frame,(nv 28 (by decide) (by decide)).trans init.scratch,
    (nv 19 (by decide) (by decide)).trans init.event,
    (nv 20 (by decide) (by decide)).trans (init.state.trans ?_),
    (nv 21 (by decide) (by decide)).trans init.temporary⟩
  · exact (congrArg State.status h.2.2.1).trans (at_save g).live
  · rw [init.memory];exact header

theorem Saved.event (g : SaveGrant s) (h : Saved s t tr)
    (input : EventData s.mem.read8 s.mem.read64 (s.readReg64 .x1) req)
    (off : ∀ i < req.extent, 96 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 i - (s.sp - 96)).toNat)
    (apart : ∀ i < req.extent, ∀ j < 1544,
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ tmpPtr s + BitVec.ofNat 64 j) :
    EventData t.mem.read8 t.mem.read64 (t.readReg64 .x19) req := by
  rw [(h.registers g).2.2.2.1]
  apply input.move
  have transfer := h.1.2.2
  rw [(at_save g).dst,(at_save g).memory] at transfer
  intro i hi
  exact (transfer.frame _ (apart i hi)).trans (read8_of_cell _ (writeWords_outside _ _ _ 12 _ (off i hi)))

end Discv5.RecordChange.ARM64
