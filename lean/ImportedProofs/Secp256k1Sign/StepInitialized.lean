import ImportedProofs.Secp256k1Sign.StepRestart

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

def ClockBytes (state scratch q : Word) :=
  Within (state+152) 8 q ∨ Within (scratch+24) 8 q ∨
  Within (scratch+8) 8 q ∨ Within (scratch+16) 8 q

structure Initialized (m : Memory) (state scratch actions : Word) (i : Input) (es : List Event) : Prop where
  clock : ClockWords m state scratch actions (start i es).now
  digest : octets m (state+112) 32 = (start i es).key.toList
  queue : EmptyQueue m actions (BitVec.ofNat 64 i.capacity)
  offset : m.read64 (actions+8) = BitVec.ofNat 64 (start i es).offset
  used : m.read64 (actions+16) = BitVec.ofNat 64 (start i es).used

variable {m n : Memory} {state scratch actions time : Word} {i : Input} {es : List Event}

theorem ClockWords.keep (h : ClockWords m state scratch actions time)
    (same : ∀ p, ClockBytes state scratch p → n.read8 p = m.read8 p) :
    ClockWords n state scratch actions time :=
  ⟨(read_protected same _ (fun j hj => .inl ⟨j,hj,rfl⟩)).trans h.current,
    (read_protected same _ (fun j hj => .inr (.inl ⟨j,hj,rfl⟩))).trans h.clock,
    (read_protected same _ (fun j hj => .inr (.inr (.inl ⟨j,hj,rfl⟩)))).trans h.node,
    (read_protected same _ (fun j hj => .inr (.inr (.inr ⟨j,hj,rfl⟩)))).trans h.queue⟩

def QueueSpace (state scratch actions : Word) :=
  ∀ p, ClockBytes state scratch p ∨ Within (state+112) 32 p → ¬Within (actions+8) 16 p

theorem initialized (clock : ClockWords m state scratch actions (start i es).now)
    (digest : octets m (state+112) 32 = (start i es).key.toList)
    (size : (m.read64 actions).toNat = i.capacity)
    (apart : QueueSpace state scratch actions) :
    Initialized (queueMemory m actions) state scratch actions i es := by
  have same (p : Word) (hp : ClockBytes state scratch p ∨ Within (state+112) 32 p) :
      (queueMemory m actions).read8 p = m.read8 p :=
    Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ (apart p hp))
  have q := queue_words m actions
  refine ⟨clock.keep (fun p h => same p (.inl h)),?_,?_,q.offset,q.used⟩
  · rw [← digest]
    apply List.ext_getElem
    · simp [octets]
    · intro j hj _
      have lt : j < 32 := by simpa [octets] using hj
      simp [octets]
      exact same _ (.inr ⟨j,lt,rfl⟩)
  · rw [← size,BitVec.ofNat_toNat]
    exact q

end Discv5.Step
