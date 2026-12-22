import ImportedProofs.Secp256k1Sign.StepBuffer

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {es : List Event} {e : Event}

/-- A view of the unconsumed suffix in the second pass. -/
structure Cursor (m : ReadByte) (a stop : Word) (b : Stream) (p n : Nat) (es : List Event) : Prop where
  position : a.toNat + n = stop.toNat
  aligned : a.toNat % 8 = 0
  bytes : EventBytes m a b p n
  checked : Checked b p n es

variable {stop : Word}

theorem Cursor.done (h : Cursor m a stop b p n es) : stop ≤ a ↔ es = [] := by
  have bounds := h.position
  have extent := h.checked.extent
  rw [BitVec.le_def]
  cases es with
  | nil =>
    have empty : n = 0 := extent.1.symm
    exact ⟨fun _ => rfl,fun _ => by omega⟩
  | cons e rest =>
    have size : (rest.length + 1) * 16 ≤ n := extent.2.1
    exact ⟨fun _ => by omega,fun bad => by contradiction⟩

theorem Cursor.head (h : Cursor m a stop b p n (e :: es)) :
    e = event b p ∧ 16 ≤ e.size ∧ e.size % 8 = 0 ∧ e.size ≤ n ∧
    body b p e.size e.kind = true ∧ EventBytes m a b p e.size := by
  have all := h.bytes
  cases h.checked with
  | cons _ read size align valid _ =>
    exact ⟨read,size,align,by omega,valid,fun i hi => all i (by omega)⟩

theorem Cursor.advance (h : Cursor m a stop b p n (e :: es)) :
    let next := a + BitVec.ofNat 64 e.size
    a < next ∧ next ≤ stop ∧ Cursor m next stop b (p+e.size) (n-e.size) es := by
  have bounds := h.position
  have aligned := h.aligned
  have all := h.bytes
  cases h.checked with
  | @cons _ rest _ _ _ size align _ tail =>
    have next : (a + BitVec.ofNat 64 e.size).toNat = a.toNat + e.size := by
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat];omega),BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [Nat.add_sub_cancel_left,BitVec.lt_def,BitVec.le_def]
    refine ⟨by omega,by omega,by omega,by omega,?_,tail⟩
    intro j hj
    exact all.slice _ _ (by omega)

theorem Cursor.header {load : Word → Word} (h : Cursor m a stop b p n (e :: es))
    (view : WordView m load a n) :
    (load a).toNat = e.size ∧ (load (a+8)).toNat = e.kind ∧
    16 ≤ (load a).toNat ∧ (load a).toNat % 8 = 0 ∧ load a ≤ stop - a := by
  obtain ⟨read,size,align,fit,_,_⟩ := h.head
  have len : load a = word b p := by simpa using h.bytes.load view 0 (by omega) (by decide)
  have kind : load (a+8) = word b (p+8) := h.bytes.load view 8 (by omega) (by decide)
  have sz : (load a).toNat = e.size := by rw [len,read]; rfl
  have pos := h.position
  refine ⟨sz,by rw [kind,read];rfl,by omega,by omega,?_⟩
  rw [BitVec.le_def,BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

end Discv5.Step
