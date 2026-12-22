import ImportedProofs.Secp256k1Sign.StepBuffer

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

/-- During the first pass the suffix may still contain malformed events. -/
structure Pending (m : ReadByte) (a stop : Word) (b : Stream) (p n : Nat) : Prop where
  position : a.toNat + n = stop.toNat
  aligned : a.toNat % 8 = 0
  bytes : EventBytes m a b p n

variable {stop : Word} {load : Word → Word}

theorem Pending.done (h : Pending m a stop b p n) : stop ≤ a ↔ n = 0 := by
  have := h.position
  rw [BitVec.le_def]
  omega

theorem Pending.left (h : Pending m a stop b p n) : (stop - a).toNat = n := by
  have := h.position
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem Pending.advance (h : Pending m a stop b p n) {k : Nat}
    (size : 16 ≤ k) (align : k % 8 = 0) (fits : k ≤ n) :
    let next := a + BitVec.ofNat 64 k
    a < next ∧ next ≤ stop ∧ Pending m next stop b (p+k) (n-k) := by
  have := h.position
  have al := h.aligned
  have next : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [BitVec.lt_def,BitVec.le_def]
  exact ⟨by omega,by omega,by omega,by omega,fun i hi => h.bytes.slice k i (by omega)⟩

inductive Head where
  | done
  | malformed
  | item (size kind : Word)
  deriving DecidableEq

/-- Only read the kind after the complete event has been shown to fit. -/
def inspect (load : Word → Word) (a stop : Word) : Head :=
  if stop ≤ a then .done
  else if stop - a < 16 then .malformed
  else
    let k := load a
    if k < 16 then .malformed
    else if k &&& 7 ≠ 0 then .malformed
    else if stop - a < k then .malformed
    else .item k (load (a+8))

theorem aligned_mask (k : Word) : k &&& 7 = 0 ↔ k.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_and]
  change k.toNat &&& 7 = 0 ↔ _
  rw [show 7 = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

theorem Pending.header (h : Pending m a stop b p n) (view : WordView m load a n) (room : 16 ≤ n) :
    load a = word b p ∧ load (a+8) = word b (p+8) := by
  have first := h.bytes.load view 0 (by omega) (by decide)
  simp at first
  exact ⟨first,h.bytes.load view 8 (by omega) (by decide)⟩

def head (b : Stream) (p n : Nat) : Head :=
  if n = 0 then .done
  else if n < 16 then .malformed
  else if 16 ≤ (event b p).size ∧ (event b p).size % 8 = 0 ∧ (event b p).size ≤ n then
    .item (word b p) (word b (p+8))
  else .malformed

theorem Pending.inspect (h : Pending m a stop b p n) (view : WordView m load a n) :
    Step.inspect load a stop = head b p n := by
  unfold Step.inspect head
  have small : stop-a < 16 ↔ n < 16 := by rw [BitVec.lt_def,h.left]; rfl
  by_cases zero : n = 0
  · rw [if_pos (h.done.mpr zero),if_pos zero]
  rw [if_neg (mt h.done.mp zero),if_neg zero]
  by_cases short : n < 16
  · rw [if_pos short,if_pos (small.mpr short)]
  rw [if_neg short,if_neg (mt small.mp short)]
  obtain ⟨size,kind⟩ := h.header view (by omega)
  simp only [event,size,kind,BitVec.lt_def,h.left,ne_eq,aligned_mask]
  change (if (word b p).toNat < 16 then _ else _) = _
  split_ifs <;> first | rfl | omega

end Discv5.Step
