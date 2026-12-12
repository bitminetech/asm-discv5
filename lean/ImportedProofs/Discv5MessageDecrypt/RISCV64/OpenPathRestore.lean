import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenRestore
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenInitialGrants
import Proofs.AES128GCMAD.RISCVRestore

namespace Discv5.MessageDecrypt.RISCV64.Open

open Crypto.AES128GCMAD.RISCV64 (checkFragment returnCode)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.AES128CTR.RISCV64 (observations run_core runDecoded)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperSavedMemory wrapperReturn WrapperReturnResult
  wrapper_return_effect wrapper_saved_base)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 11000 in
theorem path_restore_native {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0x278)
    (stack : s.reg 2#5 = wrapperStack call.cpu)
    (frame : ∀ (i : Fin 13) (j : Fin 8),
      let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      s.mem.cells p = (wrapperSavedMemory call.cpu).cells p) :
    OpenSerial base s (observations returnCode s) (wrapperReturn s) ∧
      WrapperReturnResult call.cpu s (wrapperReturn s) := by
  have rights (i : Fin 13) : s.mem.canRead (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)
    have aligned : p.toNat % 8 = 0 := by
      change (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
      rw [wrapper_saved_base, BitVec.add_assoc, ← show BitVec.ofNat 64 816 = 816#64 from rfl,
        ← BitVec.ofNat_add]
      exact aligned_offset _ _ 8 (by decide) (by have h := workspace_aligned call; omega) (by omega)
    have before : (Access.read p .double).permitted call.cpu.mem = true := by
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
      exact saved_read call i
    simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and] using
      path.keeps_grant (.read p .double) before
  have run := wrapper_segment call path (by decide +kernel : checkFragment 0x278 returnCode = true)
    pc (return_grants call stack rights)
  have state : (runDecoded returnCode s) = wrapperReturn s := by
    rw [returnCode, run_core]
    rfl
  exact ⟨state ▸ run, wrapper_return_effect call.cpu s stack call.link frame⟩

end Discv5.MessageDecrypt.RISCV64.Open
