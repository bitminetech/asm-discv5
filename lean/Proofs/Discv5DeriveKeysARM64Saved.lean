import Proofs.Discv5DeriveKeysARM64Tail
import Proofs.Discv5DeriveKeysPreserve

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_outside writeWords_word)

def Saved (s : State) (m : Memory) : Prop :=
  ∀ i : Fin 12, m.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)

theorem entered_saved (s : State) : Saved s (preparedMemory s) := by
  have retained : Retains (frameMem s 96#64) (preparedMemory s) (frameSP s) 752 848 :=
    header_preserves _ _ (by decide) (by decide)
  intro i
  have kept := retained.word (752 + 8 * i.val) (by omega) (by omega)
  have top : frameSP s + BitVec.ofNat 64 752 = s.sp - 96#64 := by unfold frameSP; bv_omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, top] at kept
  exact kept.trans (writeWords_word s.mem _ (fun j => s.readReg64 (savedRegister j)) 12 i.val
    i.isLt (by decide))

theorem entered_unchanged (s : State) (a : Address)
    (away : 848 ≤ (a - frameSP s).toNat) :
    (preparedMemory s).cells a = s.mem.cells a := by
  change (putHeader (frameMem s 96#64) (frameSP s) 64 33).cells a = _
  rw [putHeader_outside _ _ _ _ _ (by omega)]
  apply writeWords_outside
  unfold frameSP at away
  bv_omega

theorem Saved.keep {s : State} {m n : Memory} (saved : Saved s m)
    (same : Retains m n (frameSP s) 752 848) : Saved s n := by
  intro i
  have kept := same.word (752 + 8 * i.val) (by omega) (by omega)
  have top : frameSP s + BitVec.ofNat 64 752 = s.sp - 96#64 := by unfold frameSP; bv_omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, top] at kept
  exact kept.trans (saved i)

theorem restore_abi {s body : State} (frame : body.sp = frameSP s)
    (saved : Saved s body.mem) (access : ExitAccess body) :
    let t := runDecoded leave body
    t.sp = s.sp ∧ t.pc = s.readReg64 .lr ∧
    (∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
    t.readReg64 .x0 = body.readReg64 .x0 ∧ t.mem = body.mem ∧ t.status = body.status := by
  have h := exit_effect body access
  refine ⟨h.stack.trans ?_, h.pc.trans ?_, fun i => (h.saved i).trans ?_, h.status, h.memory, h.live⟩
  · rw [frame, frameSP]
    bv_omega
  · have addr : body.sp + 760 = s.sp - 96#64 + BitVec.ofNat 64 (8 * 1) := by
      rw [frame, frameSP]
      bv_omega
    rw [addr]
    exact saved ⟨1, by decide⟩
  · have addr : body.sp + 752 = s.sp - 96#64 := by rw [frame, frameSP]; bv_omega
    rw [addr]
    exact saved i

end Discv5.DeriveKeys.ARM64
