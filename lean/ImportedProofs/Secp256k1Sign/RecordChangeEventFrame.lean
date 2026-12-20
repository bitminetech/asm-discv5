import ImportedProofs.Secp256k1Sign.RecordChangeEvent

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

def Request.extent : Request → Nat
  | .entry e => 48 + e.value.length
  | _ => 48

variable {m n : Memory} {a : Address} {req : Request} {k : Nat}

theorem EventFrame.word (same : EventFrame m.read8 n.read8 a k)
    (i : Nat) (lo : 48 ≤ k) (hi : i+8 ≤ 48) :
    n.read64 (a + BitVec.ofNat 64 i) = m.read64 (a + BitVec.ofNat 64 i) :=
  EventFrame.word_at (m := m) (other := n.read8) (a := a) (fun j hj => same j (by omega))
    i hi (read_count n _)

theorem EventData.move (h : EventData m.read8 m.read64 a req)
    (same : EventFrame m.read8 n.read8 a req.extent) :
    EventData n.read8 n.read64 a req := by
  have lo : 48 ≤ req.extent := by cases req <;> simp [Request.extent]
  have tag : n.read64 (a+8) = m.read64 (a+8) := same.word 8 lo (by decide)
  have first : n.read64 (a+16) = m.read64 (a+16) := same.word 16 lo (by decide)
  cases h with
  | entry name valid fields =>
    refine .entry (tag.trans name) valid ?_
    have second : n.read64 (a+40) = m.read64 (a+40) := same.word 40 lo (by decide)
    rw [first,second]
    exact fields.move valid.1 same
  | endpoint name fields =>
    refine .endpoint (tag.trans name) ?_
    have second : n.read64 (a+16+8#64) = m.read64 (a+16+8#64) := by
      rw [BitVec.add_assoc]
      exact same.word 24 lo (by decide)
    rw [first,second]
    exact fields.move (fun j hj => same j (by omega))

end Discv5.RecordBuild.Change
