import ImportedProofs.Secp256k1Sign.ReturnARM64

namespace Discv5.IDSign.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells frameMem writeWords_word)

variable {fast os base} {c : Nested fast os base} {entry out : State}

theorem frame_of_entry (stack : c.cpu.sp = entry.sp - 288)
    (access : Discv5.IDVerify.ARM64.ExitAccess c.cpu)
    (kept : ∀ i < 96, c.cpu.mem.cells (entry.sp - 96 + BitVec.ofNat 64 i) =
      (frameMem entry 96).cells (entry.sp - 96 + BitVec.ofNat 64 i)) :
    Frame entry c.cpu := by
  refine ⟨stack,?_,access⟩
  intro i
  have address : c.cpu.sp + 192#64 = entry.sp - 96#64 := by rw [stack]; bv_omega
  change c.cpu.mem.read64 (c.cpu.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) = _
  rw [address]
  refine (read64_eq_of_cells (n := frameMem entry 96) _ ?_).trans ?_
  · intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact kept _ (by have := i.isLt; have := j.isLt; omega)
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Scheduled.frame {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick actual events} (run : Scheduled c env tick actual events out) (initial : Frame entry c.cpu)
    (visible : ∀ i < 96, let p := entry.sp - 96 + BitVec.ofNat 64 i
                         scope.protected p ∧ ¬ (borrowScope fast os base c.cpu).exclusive p) :
    Frame entry (translate out) := by
  have effects := status_effect out
  have stack := effects.2.2.2.1.trans run.2.1.stack
  have same (i : Fin 12) : CellsOnRange (translate out).mem c.cpu.mem
      (c.cpu.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 := by
    intro j hj
    have address : c.cpu.sp + 192#64 = entry.sp - 96#64 := by rw [initial.stack]; bv_omega
    rw [effects.2.2.1,address,BitVec.add_assoc,← BitVec.ofNat_add]
    have a := visible (8 * i.val + j) (by have := i.isLt; omega)
    exact run.2.2.1 _ a.1 a.2
  refine ⟨stack.trans initial.stack,?_,?_,?_⟩
  · intro i
    change (translate out).mem.read64 ((translate out).sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [stack,read64_eq_of_cells (n := c.cpu.mem) _ (fun j => same i j.val j.isLt)]
    exact initial.saved i
  · rw [stack]
    exact initial.access.aligned
  · intro i
    rw [stack,canRead_cells_eq _ _ _ _ (same i)]
    exact initial.access.readable i

end Discv5.IDSign.ARM64
