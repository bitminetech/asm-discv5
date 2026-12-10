import Proofs.Discv5SessionPutARM64RawPublic
import Proofs.Discv5SessionPutARM64SelectionInputs
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind Discv5.SessionFind.ARM64

/-- Public lookup fields are stable whenever the caller's intervening writes
leave their physical bytes unchanged. No assumption separates key sources. -/
theorem raw_find_public_from_frame (s t : State) (untouched : Address → Prop)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (ctxreg : t.readReg64 .x0 = s.readReg64 .x0)
    (idreg : t.readReg64 .x1 = s.readReg64 .x1)
    (epreg : t.readReg64 .x2 = s.readReg64 .x2)
    (frame : ∀ a, untouched a → t.mem.cells a = s.mem.cells a)
    (contextApart : ∀ i < 8, untouched (s.readReg64 .x0+8#64+BitVec.ofNat 64 i))
    (markerApart : ∀ k < 256, ∀ i < 8, untouched (slotAddress (table s) k + 64#64 + BitVec.ofNat 64 i))
    (idApart : ∀ k < 256, ∀ i < 32, untouched (slotAddress (table s) k + 0#64 + BitVec.ofNat 64 i))
    (epApart : ∀ k < 256, ∀ i < 32, untouched (slotAddress (table s) k + 32#64 + BitVec.ofNat 64 i))
    (requestApart : ∀ i < 32, untouched (s.readReg64 .x1+BitVec.ofNat 64 i))
    (endpointApart : ∀ i < 32, untouched (s.readReg64 .x2+BitVec.ofNat 64 i)) :
    RawFindPublicEq s t := by
  have same8 (a : Address) (h : untouched a) : t.mem.read8 a = s.mem.read8 a := by
    simp only [Memory.read8, frame a h]
  have same64 (a : Address) (h : ∀ i < 8, untouched (a+BitVec.ofNat 64 i)) : t.mem.read64 a = s.mem.read64 a := by
    apply read64_cells_same
    intro i hi; exact frame _ (h i hi)
  have tableEq : table t = table s := by
    simp only [table,context,ctxreg]
    rw [same64 _ contextApart]
  refine ⟨pc,?_,lr,?_,idreg.symm,epreg.symm,tableEq.symm,?_,?_,?_,?_,?_⟩
  · simp [stack,sp]
  · simp [context,ctxreg]
  · intro i hi; simpa [ARM64.request,needle,idreg] using (same8 _ (requestApart i hi)).symm
  · intro i hi; simpa [endpointBytes,endpoint,epreg] using (same8 _ (endpointApart i hi)).symm
  · intro k hk
    simp only [slotData,readSlot,tableEq,stateOffset]
    exact (same64 _ (markerApart k hk)).symm
  · intro k hk _ i hi
    simp only [slotData,readSlot,tableEq,identifierOffset]
    exact (same8 _ (idApart k hk i hi)).symm
  · intro k hk _ i hi
    simp only [slotData,readSlot,tableEq,endpointOffset]
    exact (same8 _ (epApart k hk i hi)).symm
end Discv5.SessionPut.ARM64
