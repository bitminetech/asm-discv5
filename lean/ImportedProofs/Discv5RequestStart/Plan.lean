import ImportedProofs.Discv5RequestDispatch.Table

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure Args where
  node : Word
  kind : Word
  count : Word
  distances : Word

def Args.Valid (a : Args) := a.count.toNat ≤ 3

/-- FINDNODE carries the low three little-endian pairs. The remaining
    register bits do not contribute to the wire message. -/
def Args.pairs (a : Args) :=
  (List.range a.count.toNat).map fun k => a.distances.extractLsb' (16*k) 16

def Args.message (a : Args) (id sequence : Word) : Wire :=
  ⟨id,a.kind.setWidth 8,sequence,a.pairs⟩

def search (active : Nat → BitVec 8) (j : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if active j = 0 then some j else search active (j+1) k

def vacant (l : Layout) (m : Memory) := search (marker m l) 0 32

def next (l : Layout) (m : Memory) := m.read64 (l.state+176)+1

def message (l : Layout) (a : Args) (m : Memory) :=
  a.message (next l m) (m.read64 (l.state+104))

def packet (l : Layout) (a : Args) (i : Input) (m : Memory) :=
  (message l a m).packet i

structure Result where
  address : Word
  id : Word
  sent : Option SendMessage.Result

/-- Queue exhaustion can suppress the action, but an allocated request
    still receives the nonce selected by the transport. -/
def reference (l : Layout) (a : Args) (i : Input) (m : Memory) : Result :=
  match vacant l m with
  | none => ⟨0,m.read64 (l.state+176),none⟩
  | some j => ⟨(record l j).base,next l m,some (SendMessage.reference (packet l a i m))⟩

variable {a : Args} {m : Memory} {l : Layout} {i : Input}

theorem message_valid (h : a.Valid) : (message l a m).Valid := by
  intro _
  simpa [message,Args.message,Args.pairs] using h

theorem packet_valid (v : l.Valid i) (off : l.messageOffset = 24) (h : a.Valid) :
    l.Valid (packet l a i m) := Wire.valid_packet _ (message_valid h) v off

variable {active : Nat → BitVec 8} {j k p : Nat}

theorem searched (found : search active j k = some p) :
    j ≤ p ∧ p < j+k ∧ active p = 0 ∧ ∀ z, j ≤ z → z < p → active z ≠ 0 := by
  induction k generalizing j with
  | zero => simp [search] at found
  | succ k ih =>
    rw [search] at found
    split at found
    · cases found
      exact ⟨Nat.le_refl _,by omega,by assumption,by intros; omega⟩
    · rename_i busy
      obtain ⟨lo,hi,empty,skips⟩ := ih found
      refine ⟨by omega,by omega,empty,?_⟩
      intro z lower lt
      by_cases eq : z = j
      · exact eq.symm ▸ busy
      · exact skips z (by omega) lt

theorem exhausted (full : search active j k = none) :
    ∀ z, j ≤ z → z < j+k → active z ≠ 0 := by
  induction k generalizing j with
  | zero => intros; omega
  | succ k ih =>
    rw [search] at full
    split at full
    · cases full
    · rename_i busy
      intro z lower lt
      by_cases eq : z = j
      · exact eq.symm ▸ busy
      · exact ih full z (by omega) (by omega)

theorem first_free (found : vacant l m = some j) :
    j < 32 ∧ marker m l j = 0 ∧ ∀ z < j, marker m l z ≠ 0 := by
  obtain ⟨_,lt,empty,busy⟩ := searched found
  exact ⟨lt,empty,fun z => busy z (Nat.zero_le _)⟩

theorem busy (full : vacant l m = none) : ∀ z < 32, marker m l z ≠ 0 :=
  fun z => exhausted full z (Nat.zero_le _)

theorem returns_zero (v : l.Valid i) :
    (reference l a i m).address = 0 ↔ ∀ z < 32, marker m l z ≠ 0 := by
  unfold reference
  cases eq : vacant l m with
  | none => exact ⟨fun _ => busy eq,fun _ => rfl⟩
  | some z =>
    obtain ⟨fit,zero,_⟩ := first_free eq
    exact ⟨fun h => False.elim (record_nonzero v fit h),fun h => False.elim (h z fit zero)⟩

end Discv5.RequestStart
