import ImportedProofs.Discv5ChallengeNew.RISCV64.Projection

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.NodeFind (Slot reference search qualifies slotCount identifierSize)

noncomputable def senderBytes (s : CPU) (i : Nat) : BitVec 8 :=
  if h : i < 32 then (cpuInput s).sender ⟨i, h⟩ else 0#8

noncomputable def selected (s : CPU) : Option Nat := NodeFind.reference (cpuInput s).nodes (senderBytes s)

theorem search_congr_borrowed {l r : Nat → Slot} {x y : Nat → BitVec 8}
    (needle : ∀ i < 32, x i = y i) (markers : ∀ i < slotCount, (l i).marker = (r i).marker)
    (identifiers : ∀ i < slotCount, ∀ j < 32, (l i).identifier j = (r i).identifier j)
    (start remaining : Nat) (inside : start + remaining ≤ slotCount) :
    search l x start remaining = search r y start remaining := by
  induction remaining generalizing start with
  | zero => rfl
  | succ remaining ih =>
    have one : start < slotCount := by omega
    have matchID : (Discv5.Reference.byteEqual (l start).identifier x 32 == 1#64) =
        (Discv5.Reference.byteEqual (r start).identifier y 32 == 1#64) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      change (Discv5.Reference.byteEqual (l start).identifier x 32 = 1) ↔
        (Discv5.Reference.byteEqual (r start).identifier y 32 = 1)
      rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
      exact forall_congr' (fun j => imp_congr_right (fun within => by
        rw [needle j within, identifiers start one j within]))
    simp only [search, qualifies, identifierSize, markers start one, matchID]
    split
    · rfl
    · exact ih (start + 1) (by omega)

theorem selected_bound (s : CPU) {j : Nat} (chosen : selected s = some j) : j < slotCount := by
  have go (start remaining : Nat) (found : search (cpuInput s).nodes (senderBytes s) start remaining = some j) :
      j < start + remaining := by
    induction remaining generalizing start with
    | zero => simp [search] at found
    | succ remaining ih =>
      unfold search at found
      split at found
      · exact (Option.some.inj found).symm ▸ (by omega : start < start + (remaining + 1))
      · have := ih (start + 1) found
        omega
  exact go 0 slotCount chosen

theorem result_eq {p : Placement} {m : RegisterMachine} {s : CPU}
    (table : NodeFind.RISCV64.table p m = cpuTable s)
    (needle : ∀ i < 32, NodeFind.RISCV64.request p m i = senderBytes s i)
    (markers : ∀ i < slotCount,
      (NodeFind.RISCV64.slotData p m i).marker = ((cpuInput s).nodes i).marker)
    (identifiers : ∀ i < slotCount, ∀ j < 32,
      (NodeFind.RISCV64.slotData p m i).identifier j = ((cpuInput s).nodes i).identifier j) :
    NodeFind.RISCV64.resultAddress p m = ((selected s).map (cpuNode s)).getD 0 := by
  have eq := search_congr_borrowed needle markers identifiers 0 slotCount (by omega)
  unfold NodeFind.RISCV64.resultAddress selected NodeFind.reference cpuNode
  rw [eq, table]

theorem selection_readback {s stage : CPU}
    (result : stage.reg 10 = ((selected s).map (cpuNode s)).getD 0#64)
    (populated : ∀ i < slotCount, cpuNode s i ≠ 0#64)
    (sequence : ∀ i < slotCount, stage.mem.read64 (cpuNode s i + 112#64) = (cpuInput s).sequence i) :
    (lookupOut stage).reg 10 = knownSequence (cpuInput s) := by
  rw [(lookup_effect stage).2.1, result]
  change _ = ((selected s).map (cpuInput s).sequence).getD 0#64
  cases chosen : selected s with
  | none => rfl
  | some i =>
    have fits := selected_bound s chosen
    simp only [Option.map_some, Option.getD_some]
    rw [if_neg (show cpuNode s i ≠ (0 : Addr) from populated i fits)]
    exact sequence i fits

end Discv5.ChallengeNew.RISCV64
