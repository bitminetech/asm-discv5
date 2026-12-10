import Proofs.Discv5SessionPutARM64EntrySlotInputs
import Proofs.Discv5SessionPutARM64SavedTransfer
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem reference_inputs_equal
    (id id0 ep ep0 wk wk0 rk rk0 : Nat → BitVec 8) (now now0 : Address)
    (hid : ∀ i < 32, id i = id0 i) (hep : ∀ i < 32, ep i = ep0 i)
    (hw : ∀ i < 16, wk i = wk0 i) (hr : ∀ i < 16, rk i = rk0 i) (hn : now = now0) :
    (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted id ep wk rk now)) =
    (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted id0 ep0 wk0 rk0 now0)) := by
  apply List.map_congr_left
  intro i hi
  have bound : i < 112 := List.mem_range.mp hi
  simp only [Discv5.SessionPut.payloadByte,Discv5.SessionPut.inserted]
  split <;> rename_i h1
  · exact hid i h1
  split <;> rename_i h2
  · apply hep; omega
  split <;> rename_i h3
  · rw [hn]
  split <;> rename_i h4
  · apply hw; omega
  split <;> rename_i h5
  · apply hr; omega
  · rfl

theorem reference_inputs_from_frames (s t w : State) (outer child slot : Address → Prop)
    (idreg : t.readReg64 .x1 = s.readReg64 .x1) (epreg : t.readReg64 (.gpr 20) = s.readReg64 .x2)
    (wreg : w.readReg64 (.gpr 21) = s.readReg64 .x3) (rreg : w.readReg64 (.gpr 22) = s.readReg64 .x4)
    (creg : w.readReg64 (.gpr 28) = s.readReg64 .x0)
    (firstFrame : ∀ a, outer a → child a → t.mem.cells a = s.mem.cells a)
    (lastFrame : ∀ a, outer a → child a → slot a → w.mem.cells a = s.mem.cells a)
    (idApart : ∀ i < 32, outer (s.readReg64 .x1+BitVec.ofNat 64 i) ∧ child (s.readReg64 .x1+BitVec.ofNat 64 i))
    (epApart : ∀ i < 32, outer (s.readReg64 .x2+BitVec.ofNat 64 i) ∧ child (s.readReg64 .x2+BitVec.ofNat 64 i))
    (wApart : ∀ i < 16, outer (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ child (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ slot (s.readReg64 .x3+BitVec.ofNat 64 i))
    (rApart : ∀ i < 16, outer (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ child (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ slot (s.readReg64 .x4+BitVec.ofNat 64 i))
    (clockApart : ∀ i < 8, outer (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ child (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ slot (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)) :
    (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
      (fun i => t.mem.read8 (t.readReg64 .x1+BitVec.ofNat 64 i))
      (fun i => t.mem.read8 (t.readReg64 (.gpr 20)+BitVec.ofNat 64 i))
      (fun i => w.mem.read8 (w.readReg64 (.gpr 21)+BitVec.ofNat 64 i))
      (fun i => w.mem.read8 (w.readReg64 (.gpr 22)+BitVec.ofNat 64 i))
      (w.mem.read64 (w.readReg64 (.gpr 28)+24#64)))) =
    (List.range 112).map (Discv5.SessionPut.payloadByte (Discv5.SessionPut.inserted
      (fun i => s.mem.read8 (s.readReg64 .x1+BitVec.ofNat 64 i))
      (fun i => s.mem.read8 (s.readReg64 .x2+BitVec.ofNat 64 i))
      (fun i => s.mem.read8 (s.readReg64 .x3+BitVec.ofNat 64 i))
      (fun i => s.mem.read8 (s.readReg64 .x4+BitVec.ofNat 64 i))
      (s.mem.read64 (s.readReg64 .x0+24#64)))) := by
  rw [idreg,epreg,wreg,rreg,creg]
  apply reference_inputs_equal
  · intro i hi; obtain ⟨a,b⟩ := idApart i hi; simp only [Memory.read8, firstFrame _ a b]
  · intro i hi; obtain ⟨a,b⟩ := epApart i hi; simp only [Memory.read8, firstFrame _ a b]
  · intro i hi; obtain ⟨a,b,c⟩ := wApart i hi; simp only [Memory.read8, lastFrame _ a b c]
  · intro i hi; obtain ⟨a,b,c⟩ := rApart i hi; simp only [Memory.read8, lastFrame _ a b c]
  · apply read64_cells_same
    intro i hi; obtain ⟨a,b,c⟩ := clockApart i hi; exact lastFrame _ a b c
end Discv5.SessionPut.ARM64
