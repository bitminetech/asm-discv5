import Proofs.Discv5DeriveKeysPublication

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

/-- The source is the 32-byte payload of the HKDF output descriptor. -/
def OutputAway (p dst : Address) : Prop :=
  ∀ j < 32, 32 ≤ (p + 720#64 + BitVec.ofNat 64 j - dst).toNat

def partialOutput (m : Memory) (p dst : Address) (n : Nat) :=
  writeWords m dst (fun j => m.read64 (p + 720#64 + BitVec.ofNat 64 (8 * j))) n

theorem OutputAway.source {p dst : Address} (h : OutputAway p dst)
    (m : Memory) (n off : Nat) (steps : n ≤ 4) (bound : off + 8 ≤ 32) :
    (partialOutput m p dst n).read64 (p + 720#64 + BitVec.ofNat 64 off) =
      m.read64 (p + 720#64 + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro k
  rw [BitVec.add_assoc (p + 720#64), ← BitVec.ofNat_add]
  exact writeWords_outside _ _ _ n _ (Nat.le_trans (by omega) (h _ (by omega)))

def transfer (m : Memory) (p dst : Address) :=
  let u := m.write64 dst (m.read64 (p + 720#64))
  let v := u.write64 (dst + 8#64) (u.read64 (p + 728#64))
  let w := v.write64 (dst + 16#64) (v.read64 (p + 736#64))
  w.write64 (dst + 24#64) (w.read64 (p + 744#64))

def transferPairs (m : Memory) (p dst : Address) :=
  let v := (m.write64 dst (m.read64 (p + 720#64))).write64 (dst + 8#64) (m.read64 (p + 728#64))
  (v.write64 (dst + 16#64) (v.read64 (p + 736#64))).write64 (dst + 24#64) (v.read64 (p + 744#64))

private theorem after_word {p dst : Address} (m : Memory) (h : OutputAway p dst) :
    (m.write64 dst (m.read64 (p + 720#64))).read64 (p + 728#64) = m.read64 (p + 728#64) := by
  simpa [partialOutput, writeWords, BitVec.add_assoc] using h.source m 1 8 (by decide) (by decide)

theorem transfer_eq {p dst : Address} (m : Memory) (h : OutputAway p dst) :
    transfer m p dst = publish m p dst := by
  have second := h.source m 2 16 (by decide) (by decide)
  have third := h.source m 3 24 (by decide) (by decide)
  simp [partialOutput, writeWords, BitVec.add_assoc] at second third
  simp [transfer, after_word m h, second, third, publish, writeWords, BitVec.add_assoc]

theorem transferPairs_eq {p dst : Address} (m : Memory) (h : OutputAway p dst) :
    transferPairs m p dst = publish m p dst := by
  have first := h.source m 2 16 (by decide) (by decide)
  have second := h.source m 2 24 (by decide) (by decide)
  simp [partialOutput, writeWords, BitVec.add_assoc] at first second
  simp [transferPairs, first, second, publish, writeWords, BitVec.add_assoc]

end Discv5.DeriveKeys
