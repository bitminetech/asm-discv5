import ImportedProofs.Discv5RequestDispatch.Commit
import ImportedProofs.Discv5RequestStart.Install

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open NodesPack (after)

variable {l : Layout} {i : Input} {code : Word → Prop} {m n t u : Memory} {j : Fin 32} {a : Args}

def Delivered (l : Layout) (a : Args) (i : Input) (j : Fin 32) (code : Word → Prop)
    (m n t u : Memory) :=
  Deposited (selectSlot l j) (packet l a i m) j code n t u

structure Started (l : Layout) (a : Args) (i : Input) (j : Fin 32) (code : Word → Prop)
    (m u : Memory) : Prop where
  vacantSlot : vacant l m = some j.val
  counter : u.read64 (l.state+176) = next l m
  image : RecordImage m u (record l j.val).base a (next l m) (i.now+1000) (nonceAt (packet l a i m))
  untouched : ∀ k : Fin 32, k ≠ j → SameBytes m u (record l k.val)
  emitted : ∃ n t, Installed l code j a i m n ∧ Delivered l a i j code m n t u
  state : Core u l (after (packet l a i m))
  text : ∀ q, Reply.loan l code q → u.read8 q = m.read8 q

theorem finish (g : Space l i code) (ok : a.Valid) (found : vacant l m = some j.val)
    (h : Installed l code j a i m n) (d : Delivered l a i j code m n t u) :
    Started l a i j code m u := by
  have space : Space (selectSlot l j) (packet l a i m) code :=
    (g.selected j).packet (message_valid ok)
  unfold Delivered at d
  have stable (k : Nat) (fit : k < 152) (away : k < 112 ∨ 124 ≤ k) :
      u.read8 (cell l j k) = n.read8 (cell l j k) := d.keep space fit away
  have word (off : Nat) (fit : off+8 ≤ 152) (away : off+8 ≤ 112 ∨ 124 ≤ off) :
      u.read64 (cell l j off) = n.read64 (cell l j off) :=
    saved_word g fit fun k lo hi => stable k (by omega) (by omega)
  refine ⟨found,((d.counter space).first (Nat.le_refl 8)).trans h.counter,?_,?_,
    ⟨n,t,h,d⟩,Core.erase d.next,fun q hit => (d.text q hit).trans (h.changed.text g q hit)⟩
  · exact ⟨fun k hk => (stable k (by omega) (by omega)).trans (h.image.node k hk),
      (word 104 (by decide) (by decide)).trans h.image.identifier,d.value,
      (stable 124 (by decide) (by decide)).trans h.image.waiting,
      (stable 125 (by decide) (by decide)).trans h.image.kind,
      (stable 126 (by decide) (by decide)).trans h.image.purpose,
      (stable 127 (by decide) (by decide)).trans h.image.lookup,
      (word 128 (by decide) (by decide)).trans h.image.expires,
      (stable 136 (by decide) (by decide)).trans h.image.count,
      fun k lo hi => (stable k (by omega) (by omega)).trans (h.image.reserved k lo hi),
      fun k hk => (stable (140+k) (by omega) (by omega)).trans (h.image.pairs k hk),
      fun k lo hi => (stable k hi (by omega)).trans (h.image.tail k lo hi)⟩
  · intro k ne
    exact (h.changed.other g ne).trans (d.other space ne)

theorem Started.reference_result (h : Started l a i j code m u) :
    reference l a i m = ⟨(record l j.val).base,u.read64 (l.state+176),
      some (SendMessage.reference (packet l a i m))⟩ := by
  rw [reference,h.vacantSlot,h.counter]

theorem Started.first (h : Started l a i j code m u) :
    marker m l j.val = 0 ∧ ∀ z < j.val, marker m l z ≠ 0 := (first_free h.vacantSlot).2

end Discv5.RequestStart
