import Proofs.Discv5SessionPutARM64CopiesFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem outside_slot_copies (slot p : Address)
    (apart : ¬Discv5.Copy.ARM64.Within slot 64 p) :
    ¬Discv5.Copy.ARM64.Within slot 32 p ∧ ¬Discv5.Copy.ARM64.Within (slot+32#64) 32 p := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact apart ⟨i,by omega,e⟩
  · rintro ⟨i,hi,e⟩
    apply apart
    refine ⟨32+i,by omega,?_⟩
    rw [BitVec.ofNat_add]
    simpa only [BitVec.add_assoc] using e

theorem copy_union_frame {m n : Memory} (slot : Address)
    (first : ∀ p, ¬Discv5.Copy.ARM64.Within slot 32 p →
      ¬Discv5.Copy.ARM64.Within (slot+32#64) 32 p → n.cells p = m.cells p) :
    ∀ p, ¬Discv5.Copy.ARM64.Within slot 64 p → n.cells p = m.cells p := by
  intro p apart
  obtain ⟨a,b⟩ := outside_slot_copies slot p apart
  exact first p a b
end Discv5.SessionPut.ARM64
