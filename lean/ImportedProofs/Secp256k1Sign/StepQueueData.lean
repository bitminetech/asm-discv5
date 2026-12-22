import ImportedProofs.Secp256k1Sign.StepClockData

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)
open Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def queueMemory (m : Memory) (a : Word) :=
  (m.write64 (a+8#64) 24).write64 (a+16#64) 0

structure EmptyQueue (m : Memory) (a size : Word) : Prop where
  capacity : m.read64 a = size
  offset : m.read64 (a+8#64) = 24
  used : m.read64 (a+16#64) = 0

open private apart from ImportedProofs.Secp256k1Sign.StepClockData

theorem queue_words (m : Memory) (a : Word) :
    EmptyQueue (queueMemory m a) a (m.read64 a) := by
  have low := apart a 0 8 (by decide) (by decide) (by decide)
  have high := apart a 0 16 (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by bv_omega] at low high
  constructor
  · rw [queueMemory,read64_write64_disjoint _ _ _ _ high,read64_write64_disjoint _ _ _ _ low]
  · rw [queueMemory,read64_write64_disjoint _ _ _ _ (apart a 8 16 (by decide)
      (by decide) (by decide)),read64_write64]
  · rw [queueMemory,read64_write64]

theorem queue_outside (m : Memory) (a q : Word) (h : ¬Within (a+8) 16 q) :
    (queueMemory m a).cells q = m.cells q := by
  rw [queueMemory,write64_outside,write64_outside]
  · rintro ⟨j,hj,rfl⟩
    exact h ⟨j,by omega,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact h ⟨8+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc a 8];rfl⟩

theorem queue_event (m : Memory) (a p : Word)
    (apart : ∀ j < 8, ¬Within (a+8) 16 (p+8+BitVec.ofNat 64 j)) :
    (queueMemory m a).read64 (p+8) = m.read64 (p+8) := by
  rw [queueMemory,read64_write64_disjoint,read64_write64_disjoint]
  · rintro i hi ⟨j,hj,eq⟩
    exact apart i hi ⟨j,by omega,eq⟩
  · rintro i hi ⟨j,hj,eq⟩
    exact apart i hi ⟨8+j,by omega,by rw [eq,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc a 8];rfl⟩

end Discv5.Step
