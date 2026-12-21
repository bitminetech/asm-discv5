import ImportedProofs.Secp256k1Sign.InitSeed

namespace Discv5.Init

open Discv5.Baseline (Address)
open Discv5.Bucket.ARM64 (packed_wordBytes)
open Action (littleByte)
open Arm64 (Memory)

set_option maxRecDepth 26000
set_option maxHeartbeats 2700000

structure LoadedConfig (m : Memory) (p : Address) (c : Config) : Prop where
  seq : m.read64 (p + 32) = c.seq.toBitVec
  now : m.read64 (p + 72) = c.now.toBitVec
  port : m.read64 (p + 80) = (BitVec.ofNat 64 c.port.toNat)
  family : m.read64 (p + 88) = c.family.toBitVec
  bucketLimit : m.read64 (p + 112) = c.bucketLimit.toBitVec
  tableLimit : m.read64 (p + 120) = c.tableLimit.toBitVec
  subnet4 : m.read64 (p + 128) = c.subnet4.toBitVec
  subnet6 : m.read64 (p + 136) = c.subnet6.toBitVec
  limitLan : m.read64 (p + 144) = c.limitLan.toBitVec

variable {m : Memory} {p : Address} {c : Config}

theorem Slice.word (h : Slice m p 152 c.byte) (off : Nat) (w : Address)
    (endAt : off + 8 ≤ 152)
    (encoded : ∀ i < 8, c.byte (off+i) = littleByte w i) :
    m.read64 (p + BitVec.ofNat 64 off) = w := by
  have b (i : Fin 8) : m.read8 (p + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) =
      w.extractLsb' (8*i.val) 8 := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,h _ (by omega),encoded _ i.isLt]
    rfl
  unfold Arm64.Memory.read64
  rw [b ⟨0,by decide⟩, b ⟨1,by decide⟩, b ⟨2,by decide⟩, b ⟨3,by decide⟩,
      b ⟨4,by decide⟩, b ⟨5,by decide⟩, b ⟨6,by decide⟩, b ⟨7,by decide⟩]
  exact packed_wordBytes _

theorem Slice.loaded (h : Slice m p 152 c.byte) : LoadedConfig m p c := by
  constructor
  case' seq => apply h.word 32 c.seq.toBitVec (by decide)
  case' now => apply h.word 72 c.now.toBitVec (by decide)
  case' port => apply h.word 80 (BitVec.ofNat 64 c.port.toNat) (by decide)
  case' family => apply h.word 88 c.family.toBitVec (by decide)
  case' bucketLimit => apply h.word 112 c.bucketLimit.toBitVec (by decide)
  case' tableLimit => apply h.word 120 c.tableLimit.toBitVec (by decide)
  case' subnet4 => apply h.word 128 c.subnet4.toBitVec (by decide)
  case' subnet6 => apply h.word 136 c.subnet6.toBitVec (by decide)
  case' limitLan => apply h.word 144 c.limitLan.toBitVec (by decide)
  all_goals
    intro i hi
    unfold Config.byte
    repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
    rw [Nat.add_sub_cancel_left]

def clamp (w cap : Address) := if cap < w then cap else w
def flag (w : Address) : Address := if w = 0 then 0 else 1

theorem clamp_eq (u cap : UInt64) : clamp u.toBitVec cap.toBitVec = (min u cap).toBitVec := by
  rw [clamp,UInt64.min_def]
  by_cases h : u ≤ cap
  · rw [if_pos h,if_neg (show ¬cap.toBitVec < u.toBitVec from Nat.not_lt.mpr (show u.toNat ≤ cap.toNat from h))]
  · rw [if_neg h,if_pos (show cap.toBitVec < u.toBitVec from Nat.lt_of_not_ge (show ¬ u.toNat ≤ cap.toNat from h))]

theorem flag_eq (u : UInt64) : flag u.toBitVec = (if u = 0 then (0 : UInt64) else 1).toBitVec := by
  rw [flag]
  by_cases h : u = 0
  · subst u; rfl
  · rw [if_neg h,if_neg (show u.toBitVec ≠ 0 from fun eq => h (UInt64.toBitVec_inj.mp eq))]
    rfl

end Discv5.Init
