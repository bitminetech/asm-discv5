import Proofs.Discv5SessionPutARM64ReadBytesFrame
import Proofs.Discv5SessionPutARM64WriteFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem payloads_apart (slot : Address) : ∀ i < 64, ∀ off ∈ [64,72,80,88,96,104],
    ¬Discv5.Zero.ARM64.Within (slot+BitVec.ofNat 64 off) 8 (slot+BitVec.ofNat 64 i) := by
  intro i hi off hOff ⟨j,hj,eq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOff
  have ii : (BitVec.ofNat 64 i).toNat = i := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have jj : (BitVec.ofNat 64 j).toNat = j := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  rcases hOff with rfl | rfl | rfl | rfl | rfl | rfl <;> bv_omega

theorem final_write_preserves_payload (s : State) :
    Discv5.Copy.ARM64.readBytes (finalWriteMem s) (s.readReg64 (.gpr 23)) 64 =
      Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 23)) 64 := by
  apply read_bytes_cells
  intro i hi
  apply final_write_outside
  exact payloads_apart _ i hi

theorem final_write_preserves_copies (s : State) :
    Discv5.Copy.ARM64.readBytes (finalWriteMem s) (s.readReg64 (.gpr 23)) 32 =
      Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 23)) 32 ∧
    Discv5.Copy.ARM64.readBytes (finalWriteMem s) (s.readReg64 (.gpr 23)+32#64) 32 =
      Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 (.gpr 23)+32#64) 32 := by
  constructor
  · apply read_bytes_cells
    intro i hi
    apply final_write_outside
    exact payloads_apart _ i (by omega)
  · apply read_bytes_cells
    intro i hi
    apply final_write_outside
    have e : s.readReg64 (.gpr 23)+32#64+BitVec.ofNat 64 i = s.readReg64 (.gpr 23)+BitVec.ofNat 64 (32+i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact payloads_apart _ (32+i) (by omega)
end Discv5.SessionPut.ARM64
