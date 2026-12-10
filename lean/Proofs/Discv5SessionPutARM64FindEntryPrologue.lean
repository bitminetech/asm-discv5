import Proofs.Discv5SessionPutARM64EntryPublicCall
import Proofs.Discv5SessionPutARM64FindEntryTransfer
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 100000 in
theorem find_images_from_frame (original linked : State)
    (entryOriginal : Discv5.SessionFind.ARM64.Entry (linked.setMem original.mem))
    (frame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack original).base 96 a → linked.mem.cells a = original.mem.cells a)
    (callerApart : ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack original).base 96 (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j))
    (calleeApart : ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack original).base 96 (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)) :
    Discv5.SessionFind.ARM64.ImageLoaded linked.pc linked.mem ∧
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.SessionFind.ARM64.target linked.pc) linked.mem := by
  have caller : Discv5.SessionFind.ARM64.ImageLoaded linked.pc linked.mem := by
    intro i
    obtain ⟨alignment,exec,word⟩ := entryOriginal.callerImage i
    have same : ∀ j < 4, linked.mem.cells (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j) = original.mem.cells (Discv5.SessionFind.ARM64.sitePC linked.pc i+BitVec.ofNat 64 j) := fun j hj => frame _ (callerApart i j hj)
    refine ⟨alignment,?_,?_⟩
    · simpa only [State.setMem,Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
    · simpa only [State.setMem,Discv5.ENREndpoint.ARM64.read32_same _ same] using word
  have callee : Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.SessionFind.ARM64.target linked.pc) linked.mem := by
    intro i hi
    obtain ⟨alignment,exec,word⟩ := entryOriginal.calleeImage i hi
    have same : ∀ j < 4, linked.mem.cells (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j) = original.mem.cells (Discv5.SessionFind.ARM64.target linked.pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j) := fun j hj => frame _ (calleeApart i hi j hj)
    refine ⟨alignment,?_,?_⟩
    · simpa only [State.setMem,Memory.canExec,Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using exec
    · simpa only [State.setMem,Discv5.ENREndpoint.ARM64.read32_same _ same] using word
  exact ⟨caller,callee⟩

set_option maxRecDepth 100000 in
theorem find_entry_from_prologue {base : Address} (s v : State)
    (vpc : v.pc = sitePC base (15 : Site)) (vsp : v.sp = (Discv5.Bucket.ARM64.stack s).base)
    (status : v.status = s.status)
    (mem : v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    (v0 : v.readReg64 .x0 = s.readReg64 .x0) (v1 : v.readReg64 .x1 = s.readReg64 .x1)
    (v2 : v.readReg64 .x2 = s.readReg64 .x2)
    (findEntry : Discv5.SessionFind.ARM64.Entry (findEntryProxy base s))
    (apart : PublicInputsOutside s)
    (callerApart : ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.sitePC (linkedFind v).pc i+BitVec.ofNat 64 j))
    (calleeApart : ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.target (linkedFind v).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)) :
    Discv5.SessionFind.ARM64.Entry (linkedFind v) := by
  let linked := linkedFind v
  have entryOriginal : Discv5.SessionFind.ARM64.Entry (linked.setMem s.mem) :=
    find_proxy_from_entry s v vpc vsp status v0 v1 v2 findEntry
  have tab : Discv5.SessionFind.ARM64.table linked = Discv5.SessionFind.ARM64.table s :=
    table_from_prologue s v mem v0 (fun i hi => apart _ (Or.inl ⟨i,hi,rfl⟩))
  have reads : ∀ a n, s.mem.canRead a n = true → linked.mem.canRead a n = true := by
    intro a n h
    change v.mem.canRead a n = true
    rw [mem]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read s.mem _ a _ n h
  have writes : ∀ a n, linked.mem.canWrite a n = s.mem.canWrite a n := by
    intro a n; change v.mem.canWrite a n = _; rw [mem]; exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have execs : ∀ a n, linked.mem.canExec a n = s.mem.canExec a n := by
    intro a n; change v.mem.canExec a n = _; rw [mem]; exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  have context : Discv5.SessionFind.ARM64.context linked = s.readReg64 .x0+8#64 := by
    change v.readReg64 .x0+8#64 = _; rw [v0]
  have frame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a → linked.mem.cells a = s.mem.cells a := by
    intro a h; change v.mem.cells a = _; rw [mem]; apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using h
  have ctxWords : linked.mem.read64 (Discv5.SessionFind.ARM64.context linked) = s.mem.read64 (Discv5.SessionFind.ARM64.context linked) := by
    apply read64_cells_same
    intro i hi; rw [context]; exact frame _ (apart _ (Or.inl ⟨i,hi,rfl⟩))
  have markers : ∀ i < Discv5.SessionFind.slotCount, linked.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table linked) i + 64#64) = s.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table linked) i + 64#64) := by
    intro i hi; apply read64_cells_same
    intro j hj; rw [tab]; exact frame _ (apart _ (Or.inr (Or.inl ⟨i,hi,j,hj,rfl⟩)))
  obtain ⟨caller,callee⟩ := find_images_from_frame s linked entryOriginal frame callerApart calleeApart
  have entry : Discv5.SessionFind.ARM64.Entry linked := by
    exact find_entry_transfer s linked entryOriginal caller callee reads writes execs ctxWords markers
  exact entry
end Discv5.SessionPut.ARM64
