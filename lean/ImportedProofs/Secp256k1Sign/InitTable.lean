import ImportedProofs.Secp256k1Sign.InitState
import ImportedProofs.Secp256k1Sign.RecordChangeHandoff

namespace Discv5.Init

open EntrySet (Entry)
open SetEndpoint (RawTable rawUpdate)
open RecordBuild.Change (Same slots SlotBytes StateBytes tableByte Setter Staged TablesAgree)
open Discv5.Baseline (Address)

set_option maxRecDepth 26000
set_option maxHeartbeats 1700000

def SameSlots (a b : SlotBytes) := ∀ i < 16, ∀ j < 96, a i j = b i j

theorem SameSlots.update {a b : SlotBytes} (h : SameSlots a b)
    (rows ws : List Entry) : SameSlots (rawUpdate rows a ws).bytes (rawUpdate rows b ws).bytes := by
  have eq : TablesAgree (⟨false,rows,a⟩ : RawTable) ⟨false,rows,b⟩ := ⟨rfl,h⟩
  exact (eq.fold ws).2

structure Update (rows ws : List Entry) (s t : StateBytes) (rc count : Address) : Prop where
  setter : Setter ⟨0,rows⟩ ws (slots s) (slots t) (some rc) count
  encoded : ∀ j < 8, t (496+j) = Action.littleByte count j
  frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → t i = s i

variable {rows ws : List Entry} {s t fields : StateBytes} {rc count : Address} {prior : SlotBytes}

theorem from_staged (h : Staged ⟨0,rows⟩ ws s t (some rc)) :
    ∃ n, Update rows ws s t rc n := by
  obtain ⟨n,result,encoded,frame⟩ := h
  exact ⟨n,result,encoded,frame⟩

theorem Update.apply (h : Update rows ws s t rc count)
    (same : SameSlots (slots s) prior)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → s i = fields i) :
    Same t (tableByte fields (rawUpdate rows prior ws)) ∧
    SameSlots (slots t) (rawUpdate rows prior ws).bytes ∧
    ∀ i < 2096, i < 496 ∨ 2040 ≤ i → t i = fields i := by
  have written := h.setter.table h.encoded h.frame
  have unchanged := same.update rows ws
  refine ⟨?_,fun i hi j hj => (h.setter.bytes i hi j hj).trans (unchanged i hi j hj),
    fun i hi outside => (h.frame i hi outside).trans (frame i hi outside)⟩
  intro i hi
  rw [written i hi,tableByte,tableByte]
  split
  · have a := SetEndpoint.raw_update_abstract rows (slots s) ws
    have b := SetEndpoint.raw_update_abstract rows prior ws
    have eq := congrArg Prod.snd (a.trans b.symm)
    dsimp only at eq
    rw [eq]
  split
  · rw [unchanged _ (by omega) _ (by omega)]
  exact frame i hi (by omega)

end Discv5.Init
