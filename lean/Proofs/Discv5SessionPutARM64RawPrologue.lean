import Proofs.Discv5SessionPutARM64RawPublicFrame
import Proofs.Discv5SessionPutARM64FindSelectTrace
import Proofs.Discv5SessionPutARM64FindView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind Discv5.SessionFind.ARM64

set_option maxRecDepth 8192 in
theorem raw_find_public_from_prologue {base : Address} (s v : State)
    (pc : v.pc = sitePC base (15 : Site)) (sp : v.sp = (Discv5.Bucket.ARM64.stack s).base)
    (mem : v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    (ctxreg : v.readReg64 .x0 = s.readReg64 .x0)
    (idreg : v.readReg64 .x1 = s.readReg64 .x1)
    (epreg : v.readReg64 .x2 = s.readReg64 .x2)
    (apart : ∀ a, (∃ i < 8, a = s.readReg64 .x0+8#64+BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 8, a = slotAddress (table s) k + 64#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = slotAddress (table s) k + 0#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = slotAddress (table s) k + 32#64 + BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x1+BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x2+BitVec.ofNat 64 i) →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a) :
    RawFindPublicEq (findEntryProxy base s) (linkedFind v) := by
  have frame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a →
      (linkedFind v).mem.cells a = (findEntryProxy base s).mem.cells a := by
    intro a outside
    simp only [linkedFind,findEntryProxy,State.setPC,State.writeReg64]
    rw [mem]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using outside
  apply raw_find_public_from_frame (findEntryProxy base s) (linkedFind v)
    (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a)
  · simp [findEntryProxy,linkedFind,State.setPC,State.writeReg64,pc]
  · simp [findEntryProxy,linkedFind,State.setPC,State.writeReg64,sp]
  · simp [findEntryProxy,linkedFind,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]
  · simpa [findEntryProxy,linkedFind,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using ctxreg
  · simpa [findEntryProxy,linkedFind,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using idreg
  · simpa [findEntryProxy,linkedFind,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using epreg
  · exact frame
  · intro i hi; exact apart _ (Or.inl ⟨i,hi,by simp [findEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩)
  · intro k hk i hi; exact apart _ (Or.inr (Or.inl ⟨k,hk,i,hi,by simp [findEntryProxy,table,context,slotAddress,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩))
  · intro k hk i hi; exact apart _ (Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,by simp [findEntryProxy,table,context,slotAddress,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩)))
  · intro k hk i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,by simp [findEntryProxy,table,context,slotAddress,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩))))
  · intro i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,by simp [findEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩)))))
  · intro i hi; exact apart _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,by simp [findEntryProxy,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]⟩)))))
end Discv5.SessionPut.ARM64
