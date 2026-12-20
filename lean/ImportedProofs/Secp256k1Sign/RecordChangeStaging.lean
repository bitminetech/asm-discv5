import ImportedProofs.Secp256k1Sign.RecordChangeTransaction

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address Region)
open Discv5.SetEndpoint (rawUpdate)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem read_count (m : Memory) (a : Address) (j : Nat) (hj : j < 8) :
    m.read8 (a + BitVec.ofNat 64 j) = Action.littleByte (m.read64 a) j := by
  unfold Action.littleByte Memory.read64
  generalize h0 : m.read8 (a + 0#64) = b0
  generalize h1 : m.read8 (a + 1#64) = b1
  generalize h2 : m.read8 (a + 2#64) = b2
  generalize h3 : m.read8 (a + 3#64) = b3
  generalize h4 : m.read8 (a + 4#64) = b4
  generalize h5 : m.read8 (a + 5#64) = b5
  generalize h6 : m.read8 (a + 6#64) = b6
  generalize h7 : m.read8 (a + 7#64) = b7
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    bv_decide

theorem off_table {base : Address} (fits : base.toNat + 2096 ≤ 2^64)
    (i : Nat) (hi : i < 2096) (off : i < 496 ∨ 2040 ≤ i) :
    ¬(⟨base + 496,1544⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
  simp only [show (496 : Address).toNat = 496 from rfl,Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def Staged (x : Input) (ws : List EntrySet.Entry) (before updated : StateBytes)
    (status : Option Address) : Prop :=
  ∃ count, Setter x ws (slots before) (slots updated) status count ∧
    (∀ j < 8, updated (496+j) = Action.littleByte count j) ∧
    (∀ i < 2096, i < 496 ∨ 2040 ≤ i → updated i = before i)

variable {x : Input} {ws : List EntrySet.Entry} {before updated current saved : StateBytes}
    {status : Option Address}

theorem Staged.incremented (h : Staged x ws before updated status)
    (ok : status = some 0) (inc : Same current (writeSeq (x.seq+1) updated)) :
    full x ws = false ∧ Same current (prepared before x ws) := by
  obtain ⟨_,result,encoded,frame⟩ := h
  exact result.accepted encoded frame ok inc

theorem Staged.rejected {req : Request} {sk : Vector UInt8 32}
    (h : Staged x req.writes before updated status) (bad : status ≠ some 0)
    (backup : Snapshot before saved) : Rejection x req sk before saved updated := by
  obtain ⟨_,result,encoded,frame⟩ := h
  exact .table result encoded frame bad backup

end Discv5.RecordBuild.Change
