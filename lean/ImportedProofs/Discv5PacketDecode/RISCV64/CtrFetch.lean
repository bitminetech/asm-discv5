import ImportedProofs.Discv5PacketDecode.RISCV64.CtrReady
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrLinux

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct caller_region_contains_offset)
open Discv5.MessageDecrypt.RISCV64 (child_executable child_code_readonly)
open Discv5.SendWhoareyou.RISCV64 (ctr_decoded_width)
open Discv5.Reseed.RISCV64 (SamePermission)

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

theorem ctr_region_valid (linked : LinkedImage) (r : CtrRoutine) : (ctrRegion linked r).Valid := by
  unfold Region.Valid
  cases linked <;> cases r <;> decide +kernel

theorem ctr_base_aligned (linked : LinkedImage) : (ctrAddress linked).toNat % 2 = 0 := by
  cases linked <;> decide +kernel

theorem ctr_routine_aligned (linked : LinkedImage) (r : CtrRoutine) :
    (r.address (ctrAddress linked)).toNat % 2 = 0 := by
  cases linked <;> cases r <;> decide +kernel

theorem ctr_code_owned {linked : LinkedImage} {p : Addr} (code : codeBytes (ctrAddress linked) p) :
    ∃ r, (ctrRegion linked r).Contains p := by
  obtain ⟨r,i,bound,rfl⟩ := code
  exact ⟨r, caller_region_contains_offset _ (ctr_region_valid linked r) i bound⟩

theorem ctr_checked_views {linked : LinkedImage} {q : CPU}
    (code : CtrCodeLoaded (ctrAddress linked) q.mem)
    (literals : CtrLiteralsLoaded (ctrAddress linked) q.mem)
    (exec : ∀ r, q.mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true)
    (constFit : (constantRegion linked).Valid) :
    CtrCodeLoaded (ctrAddress linked) (borrowedCtr linked q).mem ∧
    CtrLiteralsLoaded (ctrAddress linked) (borrowedCtr linked q).mem ∧
    CodeExecutable (ctrAddress linked) (borrowedCtr linked q) ∧
    ∀ r, (borrowedCtr linked q).mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true := by
  have held (r : CtrRoutine) (i : Nat) (inside : i < byteLength r.bytes + 2) :
      (ctrLoan linked q).protected ((ctrRegion linked r).base + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr (.inr (.inr ⟨r, caller_region_contains_offset _ (ctr_region_valid linked r) i inside⟩))))
  have full r : (borrowedCtr linked q).mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true :=
    child_executable (exec r) (held r)
  refine ⟨⟨code.bytes,?_⟩, ⟨literals.bytes,?_⟩, ?_, full⟩
  · intro r i inside
    exact child_code_readonly _ (held r i (by omega)) (code.readOnly r i inside)
  · intro i
    have here : (constantRegion linked).Contains
        (Crypto.AES128CTR.RISCV64.literalAddress (ctrAddress linked) i) := by
      simpa [constantRegion, Crypto.AES128CTR.RISCV64.constantRegion,
        Crypto.AES128CTR.RISCV64.literalAddress] using
        (caller_region_contains_offset (constantRegion linked) constFit i.val i.isLt)
    exact child_code_readonly _ (.inl (.inr (.inr (.inr (.inl here))))) (literals.immutable i)
  · intro r
    refine ⟨ctr_routine_aligned linked r, (allPerm_true_iff _ (·.x) _ _).mpr ?_⟩
    intro i inside
    exact (allPerm_true_iff _ (·.x) _ _).mp (full r) i (by change i < byteLength r.bytes + 2; omega)

theorem ctr_user_fetch {linked : LinkedImage} {mem : Memory}
    (exec : ∀ r, mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true)
    (r : CtrRoutine) (pc : Addr) (op : Crypto.AES128CTR.RISCV64.Op)
    (decoded : r.decode (pc - r.address (ctrAddress linked)).toNat = some op) :
    mem.canExec pc 4 = true := by
  let offset := (pc - r.address (ctrAddress linked)).toNat
  have decodedLength := r.decode_extent decoded
  have opLength := ctr_decoded_width decoded
  have fit : offset + 4 ≤ (ctrRegion linked r).bytes := by
    change offset + op.width ≤ byteLength r.bytes at decodedLength
    change offset + 4 ≤ byteLength r.bytes + 2
    omega
  have address : pc = (ctrRegion linked r).base + BitVec.ofNat 64 offset :=
    (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i inside
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ (·.x) _ _).mp (exec r) (offset + i) (by omega)

end Discv5.PacketDecode.RISCV64
