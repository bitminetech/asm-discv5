import ImportedProofs.Discv5RequestDispatch.Store

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint)

def Patch (l : Layout) (code : Address → Prop) (m n : Memory) (j : Fin 32)
    (off width : Nat) (v : Word) :=
  Store l code m n ((record l j.val).base+BitVec.ofNat 64 off) width v

def cell (l : Layout) (j : Fin 32) (off : Nat) :=
  (record l j.val).base+BitVec.ofNat 64 off

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory} {j : Fin 32}
  {off width : Nat} {v : Word}

theorem cell_in (g : Space l i code) (j : Fin 32) {k : Nat} (hk : k < 152) :
    footprint l code (cell l j k) := by
  have r := record_inside g.valid j.isLt
  exact (g.data (.inl (r.2 _ (mem_byte r.1 hk)))).1

theorem Patch.change (h : Patch l code m n j off width v) (g : Space l i code)
    (fit : off+width ≤ 152) (pos : 0 < width) : Edit l code (record l j.val) m n := by
  have r := record_inside g.valid j.isLt
  have sub := offset_within r.1 (off := off) (n := width) fit pos
  exact (Store.edit h sub.1).enlarge sub

theorem Patch.keep (h : Patch l code m n j off width v) (g : Space l i code)
    {k : Nat} (hk : k < 152) (fit : off+width ≤ 152) (away : k < off ∨ off+width ≤ k) :
    n.read8 (cell l j k) = m.read8 (cell l j k) := by
  apply Store.outside h _ (cell_in g j hk)
  intro d hd eq
  unfold cell at eq
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem Patch.value (h : Patch l code m n j off width v) {k : Nat} (lo : off ≤ k)
    (hi : k < off+width) : n.read8 (cell l j k) = v.extractLsb' (8*(k-off)) 8 := by
  have w := Store.written h (k-off) (by omega)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo] at w
  exact w

theorem Patch.single (h : Patch l code m n j off 1 v) :
    n.read8 (cell l j off) = v.setWidth 8 := Store.octet h

theorem Edit.counter (e : Edit l code (record l j.val) m n) (g : Space l i code) :
    SameBytes m n (requestCounter l) := by
  apply e.field g (counter_inside g.valid)
  have size : l.stateArea.bytes = 245392 := rfl
  have fit := j.isLt
  exact offsets_apart g.valid.state.1 (by omega) (by omega) (by decide) (by decide)

theorem Edit.epoch (e : Edit l code (record l j.val) m n) (g : Space l i code) :
    SameBytes m n (sequence l) := by
  apply e.field g (seq_inside g.valid)
  have size : l.stateArea.bytes = 245392 := rfl
  have fit := j.isLt
  exact offsets_apart g.valid.state.1 (by omega) (by omega) (by decide) (by decide)

theorem deadline_change (h : Patch l code m n j 128 8 v) (g : Space l i code) :
    Edit l code (record l j.val) m n ∧ n.read64 ((record l j.val).base+128) = v ∧
    ∀ k, k < 152 → k < 128 ∨ 136 ≤ k → n.read8 (cell l j k) = m.read8 (cell l j k) :=
  ⟨h.change g (by decide) (by decide),Store.word h,fun _ hk miss => h.keep g hk (by decide) miss⟩

end Discv5.RequestDispatch
