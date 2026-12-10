import Proofs.Discv5SessionPutARM64WriteReadyOriginal
import Proofs.Discv5SessionPutARM64EntryABI
import Proofs.Discv5SessionPutARM64ABISafety
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 8192 in
theorem final_pc_from_original {base stop : Address} (s w : State)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lower : 96 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0)
    (separate : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i+BitVec.ofNat 64 j))
    (writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*k)) 8 = true)
    (sp : w.sp = (Discv5.Bucket.ARM64.stack s).base)
    (slot : w.readReg64 (.gpr 23) = selectedAtEntry s)
    (frame : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 x →
      w.mem.cells x = (s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6)).cells x)
    (abi : ABISafety base s) :
    (finalWriteMem w).read64 (w.sp+8#64) = s.readReg64 .lr := by
  obtain ⟨trace,v,run,vpc,mem,vsp,status,v28,_,_,_,_,v0,_,_,words⟩ :=
    entry_to_find_call loaded running pc stops lower aligned separate writable
  have vsaved : SavedOriginal v s := prologue_saved_original vsp words
  have wsp : w.sp = v.sp := sp.trans vsp.symm
  have preserved : ∀ j < 12, ∀ k < 8, w.mem.cells (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) = v.mem.cells (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    intro j hj k hk
    have h := frame (v.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) (by simpa [vsp] using abi.lookup j hj k hk) (by simpa [vsp] using abi.copies j hj k hk)
    simpa [mem] using h
  have saved : SavedOriginal w s := saved_original_transfer vsaved wsp preserved
  have apart : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (w.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (w.sp+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k) := by
    intro j hj k hk off hoff
    rw [sp,slot]
    exact abi.stores j hj k hk off hoff
  have result := final_write_saved_words w apart 1 (by decide)
  simpa using result.trans saved.lr
end Discv5.SessionPut.ARM64
