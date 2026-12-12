import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenRun
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenCall
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentReturn

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128GCMAD.RISCV64 (callStack outputBuffer)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def statusSites (linked : LinkedImage) (s : CPU) :=
  testCodeSite linked :: testStatusSite linked :: (if s.reg 10#5 = 3#64 then [rejectStatusSite linked] else [])

theorem gcm_status_lt {key : AES128Key} {iv : Crypto.Reference.GcmIv} {sealed aad : ByteList}
    {capacity : Nat} : (gcmAD key iv sealed aad capacity).1 < 4 := by
  unfold gcmAD
  dsimp only
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem translated_status {r : Nat × Option ByteList} (small : r.1 < 4) (input : CPU)
    (status : input.reg 10#5 = BitVec.ofNat 64 r.1) :
    (translateNative input).reg 10#5 = BitVec.ofNat 64 (translateStatus r).1 := by
  have h : BitVec.ofNat 64 r.1 = 3#64 ↔ r.1 = 3 := by
    apply Iff.intro
    · intro same
      have eq := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat] at eq
      rw [Nat.mod_eq_of_lt (by omega : r.1 < 2^64)] at eq
      exact eq
    · intro eq; rw [eq]
  rw [(translate_native_fields input).2.1, status]
  simp only [translateStatus, h]
  split <;> rfl

theorem short_status {linked : LinkedImage} {s t g : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (gate : ParentGate linked s t g packet header)
    (short : (sealed packet.bytes header).size < 17) (permission : SamePermission s g)
    (reserved : ∀ r, r = 3#5 ∨ r = 4#5 → g.reg r = s.reg r) :
    let out := rejectStatus.step g
    LogicalLocalPath linked (wrappedAddress linked) g [rejectStatusSite linked] out ∧
    ReturnReady linked s (restoreRights s out) ∧
    out.reg 10#5 = BitVec.ofNat 64 (openMessage packet.bytes header key capacity).1 ∧ out.mem = saveMemory s := by
  have pc : g.pc = wrappedAddress linked + 130#64 := by simpa [short] using gate.taken
  refine ⟨(rejectStatus_checked linked).path pc gate.loaded gate.executable, ⟨?_, ?_, ?_, ?_,
    restore_permission s _, restore_lazy s _, ?_, ?_⟩, ?_, gate.memory⟩
  · change g.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · change (rejectStatus.step g).reg 2#5 = _
    simpa [rejectStatus, Instruction.step, reg_put, reg_advance] using gate.sp
  · exact gate.loaded
  · exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (restore_permission s _)
      (·.x) _ _).symm.trans ((Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permission
      (·.x) _ _).trans gate.executable)
  · intro p _
    exact congrArg (fun mem => mem.read8 p) gate.memory
  · intro r h
    change (rejectStatus.step g).reg r = _
    have saved := reserved r h
    rcases h with rfl | rfl <;> simpa [rejectStatus, Instruction.step, reg_put, reg_advance] using saved
  · rw [openMessage_short key capacity short]
    simp [rejectStatus, Instruction.step, reg_put, show g.reg 0#5 = 0#64 from rfl]

#print axioms short_status
end Discv5.MessageDecrypt.RISCV64
