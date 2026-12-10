import Proofs.Discv5SessionPutARM64TailRegions
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem tail_write_slot (base : Address) (s : State) :
    ∀ e ∈ writeEvents base s, ∀ p w, e.write = some (p,w) → ∀ i < w,
      Discv5.Copy.ARM64.Within (s.readReg64 (.gpr 23)) 112 (p+BitVec.ofNat 64 i) := by
  intro e he p w write i hi
  simp only [writeEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (h | h) | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at write <;> rcases write with ⟨rfl,rfl⟩
    all_goals apply offset_contained; omega
  · simp [restoreEvents,restoreOffset] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at write
  · rcases h with rfl | rfl <;> simp at write
end Discv5.SessionPut.ARM64
