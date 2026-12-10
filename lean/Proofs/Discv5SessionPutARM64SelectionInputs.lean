import Proofs.Discv5SessionPutSelectionCongr
import Proofs.Discv5SessionPutARM64SavedTransfer
import Models.Discv5SessionFindARM64
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem selection_state_congr (s t : State)
    (ctx : Discv5.SessionFind.ARM64.table s = Discv5.SessionFind.ARM64.table t)
    (idreg : Discv5.SessionFind.ARM64.needle s = Discv5.SessionFind.ARM64.needle t)
    (epreg : Discv5.SessionFind.ARM64.endpoint s = Discv5.SessionFind.ARM64.endpoint t)
    (markers : ∀ k < 256, s.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 64#64) = t.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 64#64))
    (ids : ∀ k < 256, ∀ i < 32, s.mem.read8 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 0#64 + BitVec.ofNat 64 i) = t.mem.read8 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 0#64 + BitVec.ofNat 64 i))
    (eps : ∀ k < 256, ∀ i < 32, s.mem.read8 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 32#64 + BitVec.ofNat 64 i) = t.mem.read8 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table t) k + 32#64 + BitVec.ofNat 64 i))
    (needle : ∀ i < 32, s.mem.read8 (Discv5.SessionFind.ARM64.needle t + BitVec.ofNat 64 i) = t.mem.read8 (Discv5.SessionFind.ARM64.needle t + BitVec.ofNat 64 i))
    (endpoint : ∀ i < 32, s.mem.read8 (Discv5.SessionFind.ARM64.endpoint t + BitVec.ofNat 64 i) = t.mem.read8 (Discv5.SessionFind.ARM64.endpoint t + BitVec.ofNat 64 i)) :
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s) =
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData t) (Discv5.SessionFind.ARM64.request t) (Discv5.SessionFind.ARM64.endpointBytes t) := by
  apply selected_congr_bounded
  · intro k hk
    simp only [Discv5.SessionFind.ARM64.slotData,Discv5.SessionFind.ARM64.readSlot,ctx,
      Discv5.SessionFind.stateOffset,Discv5.SessionFind.identifierOffset,Discv5.SessionFind.endpointOffset]
    exact ⟨markers k hk,ids k hk,eps k hk⟩
  · intro i hi; simpa [Discv5.SessionFind.ARM64.request,idreg] using needle i hi
  · intro i hi; simpa [Discv5.SessionFind.ARM64.endpointBytes,epreg] using endpoint i hi
end Discv5.SessionPut.ARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem selection_from_frame (s t : State) (untouched : Address → Prop)
    (ctxreg : t.readReg64 .x0 = s.readReg64 .x0)
    (idreg : t.readReg64 .x1 = s.readReg64 .x1)
    (epreg : t.readReg64 .x2 = s.readReg64 .x2)
    (frame : ∀ a, untouched a → t.mem.cells a = s.mem.cells a)
    (contextApart : ∀ i < 8, untouched (s.readReg64 .x0+8#64+BitVec.ofNat 64 i))
    (markerApart : ∀ k < 256, ∀ i < 8, untouched (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 64#64 + BitVec.ofNat 64 i))
    (idApart : ∀ k < 256, ∀ i < 32, untouched (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 0#64 + BitVec.ofNat 64 i))
    (epApart : ∀ k < 256, ∀ i < 32, untouched (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 32#64 + BitVec.ofNat 64 i))
    (requestApart : ∀ i < 32, untouched (s.readReg64 .x1+BitVec.ofNat 64 i))
    (endpointApart : ∀ i < 32, untouched (s.readReg64 .x2+BitVec.ofNat 64 i)) :
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData t) (Discv5.SessionFind.ARM64.request t) (Discv5.SessionFind.ARM64.endpointBytes t) =
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s) := by
  have same8 (a : Address) (h : untouched a) : t.mem.read8 a = s.mem.read8 a := by
    simp only [Memory.read8, frame a h]
  have same64 (a : Address) (h : ∀ i < 8, untouched (a+BitVec.ofNat 64 i)) : t.mem.read64 a = s.mem.read64 a := by
    apply read64_cells_same
    intro i hi; exact frame _ (h i hi)
  have table : Discv5.SessionFind.ARM64.table t = Discv5.SessionFind.ARM64.table s := by
    simp only [Discv5.SessionFind.ARM64.table,Discv5.SessionFind.ARM64.context,ctxreg]
    rw [same64 _ contextApart]
  apply selection_state_congr t s table
  · exact idreg
  · exact epreg
  · intro k hk; exact same64 _ (markerApart k hk)
  · intro k hk i hi; exact same8 _ (idApart k hk i hi)
  · intro k hk i hi; exact same8 _ (epApart k hk i hi)
  · intro i hi; exact same8 _ (requestApart i hi)
  · intro i hi; exact same8 _ (endpointApart i hi)
end Discv5.SessionPut.ARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem selection_from_prologue (s v : State)
    (mem : v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    (ctxreg : v.readReg64 .x0 = s.readReg64 .x0)
    (idreg : v.readReg64 .x1 = s.readReg64 .x1)
    (epreg : v.readReg64 .x2 = s.readReg64 .x2)
    (apart : ∀ a, (∃ i < 8, a = s.readReg64 .x0+8#64+BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 8, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 64#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 0#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 32#64 + BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x1+BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x2+BitVec.ofNat 64 i) →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a) :
    let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData linked) (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked) =
    Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s) := by
  dsimp only
  let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
  have frame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a → linked.mem.cells a = s.mem.cells a := by
    intro a outside
    simp only [linked,State.setPC,State.writeReg64]
    rw [mem]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using outside
  apply selection_from_frame s linked (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a)
  · simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using ctxreg
  · simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using idreg
  · simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using epreg
  · exact frame
  · intro i hi; exact apart _ (Or.inl ⟨i,hi,rfl⟩)
  · intro k hk i hi; exact apart _ (Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩))
  · intro k hk i hi; exact apart _ (Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩)))
  · intro k hk i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩))))
  · intro i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))))
  · intro i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))))
end Discv5.SessionPut.ARM64
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem table_from_prologue (s v : State)
    (mem : v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    (ctxreg : v.readReg64 .x0 = s.readReg64 .x0)
    (apart : ∀ i < 8, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x0+8#64+BitVec.ofNat 64 i)) :
    let linked := (v.writeReg64 .lr (v.pc + 4#64)).setPC (v.pc + (-236#64))
    Discv5.SessionFind.ARM64.table linked = Discv5.SessionFind.ARM64.table s := by
  change v.mem.read64 (v.readReg64 .x0+8#64) + BitVec.ofNat 64 Discv5.SessionFind.sessionsOffset = s.mem.read64 (s.readReg64 .x0+8#64) + BitVec.ofNat 64 Discv5.SessionFind.sessionsOffset
  rw [ctxreg,mem]
  have same : (s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6)).read64 (s.readReg64 .x0+8#64) = s.mem.read64 (s.readReg64 .x0+8#64) := by
    apply read64_cells_same
    intro i hi
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using apart i hi
  rw [same]
end Discv5.SessionPut.ARM64
