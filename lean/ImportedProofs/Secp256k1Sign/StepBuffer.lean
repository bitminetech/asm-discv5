import Reference.Discv5StepDispatch
import ImportedProofs.Secp256k1Sign.DatagramFields

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

/-- Bytes of the current event, measured from its size field. -/
def EventBytes (m : ReadByte) (a : Word) (b : Stream) (p n : Nat) :=
  ∀ i < n, window m a i = b (p + i)

theorem word_byte (b : Stream) (p i : Nat) (hi : i < 8) :
    Action.littleByte (word b p) i = b (p + i) := by
  let mem : Arm64.Memory := ⟨fun q => some (none,b (p + q.toNat))⟩
  have eq : mem.read64 0 = word b p := by
    simp (config := {decide := true}) [mem,Arm64.Memory.read64,Arm64.Memory.read8,word]
  rw [← eq]
  exact (Crypto.HMACSHA256.ARM64.read64_byte mem 0 ⟨i,hi⟩).trans (by
    simp [mem,Arm64.Memory.read8,Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega)])

theorem EventBytes.slice (h : EventBytes m a b p n) (k i : Nat) (hi : k + i < n) :
    window m (a + BitVec.ofNat 64 k) i = b (p+k + i) := by
  unfold EventBytes at h
  unfold window at h ⊢
  rw [BitVec.add_assoc,← BitVec.ofNat_add,h _ hi,Nat.add_assoc]

theorem EventBytes.little (h : EventBytes m a b p n) (k : Nat) (hi : k+8 ≤ n)
    (i : Nat) (small : i < 8) :
    window m (a + BitVec.ofNat 64 k) i = Action.littleByte (word b (p+k)) i := by
  rw [word_byte _ _ _ small,h.slice k i (by omega)]

def WordView (m : ReadByte) (load : Word → Word) (a : Word) (n : Nat) :=
  ∀ k, k + 8 ≤ n → k % 8 = 0 → ∀ j < 8,
    window m (a + BitVec.ofNat 64 k) j = Action.littleByte (load (a + BitVec.ofNat 64 k)) j

theorem word_view (mem : Arm64.Memory) (a : Word) (n : Nat) :
    WordView mem.read8 mem.read64 a n := by
  intro k _ _ j hj
  exact (Crypto.HMACSHA256.ARM64.read64_byte mem _ ⟨j,hj⟩).symm

theorem EventBytes.load {load : Word → Word} (h : EventBytes m a b p n)
    (view : WordView m load a n) (k : Nat) (hi : k+8 ≤ n) (aligned : k % 8 = 0) :
    load (a + BitVec.ofNat 64 k) = word b (p+k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have same := congrArg (fun x : BitVec 8 => x.getLsbD (bit%8))
    ((view k hi aligned (bit/8) (by omega)).symm.trans (h.little k hi (bit/8) (by omega)))
  simp only [Action.littleByte,BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,Nat.div_add_mod] at same
  exact same

end Discv5.Step
