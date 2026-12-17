import ImportedProofs.Discv5Timers.History
namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}


open SendMessage (Within offset_within offset_nat)
open SendMessage.Layout (atOffset)

def Cell (l : Layout) (addr : Word) (size : Nat) :=
  Within (⟨addr,size⟩ : Region) l.stateArea

theorem cell (v : l.Valid d) (off size : Nat) (fit : off + size ≤ 245392) (pos : 0 < size) :
    Cell l (l.state + BitVec.ofNat 64 off) size :=
  offset_within (r := l.stateArea) (off := off) (n := size) v.state.1 fit pos

theorem cell_aligned (v : l.Valid d) (aligned : l.state.toNat % 8 = 0)
    (off : Nat) (fit : off + 8 ≤ 245392) (ok : off % 8 = 0) :
    (l.state + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have eq : (l.state + BitVec.ofNat 64 off).toNat = l.state.toNat + off :=
    offset_nat (r := l.stateArea) (n := 8) v.state.1 fit (by decide)
  rw [eq,Nat.add_mod,aligned,ok]

theorem node_eq (l : Layout) (j off : Nat) :
    node l j + BitVec.ofNat 64 off = l.state + BitVec.ofNat 64 (2096+448*j+off) := by
  rw [node_base,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem request_eq (l : Layout) (j off : Nat) :
    request l j + BitVec.ofNat 64 off = l.state + BitVec.ofNat 64 (233136+152*j+off) := by
  rw [request_base,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem node_cell (v : l.Valid d) (small : j < NodeFind.slotCount) (off size : Nat)
    (fit : off + size ≤ 448) (pos : 0 < size) :
    Cell l (node l j + BitVec.ofNat 64 off) size := by
  change j < 442 at small
  rw [node_eq]
  exact cell v _ _ (by omega) pos

theorem request_cell (v : l.Valid d) (small : j < 32) (off size : Nat)
    (fit : off + size ≤ 152) (pos : 0 < size) :
    Cell l (request l j + BitVec.ofNat 64 off) size := by
  rw [request_eq]
  exact cell v _ _ (by omega) pos

theorem node_aligned (v : l.Valid d) (aligned : l.state.toNat % 8 = 0)
    (small : j < NodeFind.slotCount) : (node l j + 128).toNat % 8 = 0 := by
  change j < 442 at small
  change (node l j + BitVec.ofNat 64 128).toNat % 8 = 0
  rw [node_eq l j 128]
  exact cell_aligned v aligned _ (by omega) (by omega)

variable {addr val : Word} {size : Nat}

theorem saved_edit (g : Space l d (reserve l code)) (area : Cell l addr size)
    (write : RequestDispatch.Store l (reserve l code) m n addr size val) :
    ∀ q, borrow l code q → n.read8 q = m.read8 q :=
  fun q hit => (write.edit area.1).text g area q (.inl (.inl (.inl hit)))

theorem outside_cell (g : Space l d (reserve l code)) (area : Cell l addr size) :
    ∀ z < size, ¬ code (addr + BitVec.ofNat 64 z) := by
  intro z small hit
  exact (g.text _ (.inl (.inl (.inl hit)))).2
    (.inr (.inl (area.2 _ (mem_byte area.1 small))))

end Discv5.Timers
