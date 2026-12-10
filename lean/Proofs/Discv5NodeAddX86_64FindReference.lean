import Proofs.Discv5NodeAddX86_64FindRun
import Proofs.Discv5NodeAddX86_64Identifiers

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.LogDistance.X86_64 (readNodeId)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem find_table_address {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.NodeFind.X86_64.table (findCallState initial final) = tableBase initial := by
  have eq := congrArg Region.base (find_regions entry run equalDone).2.2.2.2.1
  exact eq

theorem find_request_original {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    {i : Nat} (fit : i < 32) :
    Discv5.NodeFind.X86_64.request (findCallState initial final) i = idBytes (decodedRecord initial enr).id i := by
  unfold Discv5.NodeFind.X86_64.request Discv5.NodeFind.X86_64.needle
  rw [(find_call_registers entry run equalDone).2.1]
  change (findCallState initial final).mem.read (enrBase initial + BitVec.ofNat 64 i) = idBytes (readNodeId initial.mem (enrBase initial)) i
  rw [node_id_at _ _ fit]
  apply find_mem_outside entry run equalDone
  intro hit
  have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have ne : enrInput initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 128 = 192 at h
    omega
  exact entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
    (offset_in (entry.readValid _ member) (show i < 128 by omega))

theorem find_slot_original {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    {i j : Nat} (slotFit : i < 442) (byteFit : j < 448) :
    (findCallState initial final).mem.read (Discv5.NodeFind.X86_64.slotAddress (tableBase initial) i + BitVec.ofNat 64 j) =
      initial.mem.read (Discv5.NodeFind.X86_64.slotAddress (tableBase initial) i + BitVec.ofNat 64 j) := by
  apply find_mem_outside entry run equalDone
  intro hit
  have member : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have ne : tableLoan initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 442*448 = 192 at h
    omega
  apply entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit
  unfold Discv5.NodeFind.X86_64.slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (entry.readValid _ member) (show i * Discv5.NodeFind.slotSize + j < 442*448 by
    simp only [Discv5.NodeFind.slotSize]
    omega)


theorem find_slot_address (s : Cpu) (i : Nat) :
    Discv5.NodeFind.X86_64.slotAddress (tableBase s) i = slotAddress (view s) i := by
  simp [Discv5.NodeFind.X86_64.slotAddress, slotAddress, view,
    Discv5.Reference.NodeCount.slotAddress, Discv5.Reference.NodeCount.slotSize,
    Discv5.NodeFind.slotSize, Nat.mul_comm]

private theorem qualifies_congr (a b : Discv5.NodeFind.Slot) (x y : Nat → BitVec 8)
    (marker : a.marker = b.marker)
    (bytes : ∀ j < 32, a.identifier j = b.identifier j ∧ x j = y j) :
    Discv5.NodeFind.qualifies x a = Discv5.NodeFind.qualifies y b := by
  unfold Discv5.NodeFind.qualifies
  rw [marker]
  congr 2
  unfold Discv5.Reference.byteEqual
  congr 1
  apply propext
  simp only [List.all_eq_true]
  constructor <;> intro h j hj
  · rw [← (bytes j (List.mem_range.mp hj)).1, ← (bytes j (List.mem_range.mp hj)).2]
    exact h j hj
  · rw [(bytes j (List.mem_range.mp hj)).1, (bytes j (List.mem_range.mp hj)).2]
    exact h j hj

private theorem search_congr (a b : Nat → Discv5.NodeFind.Slot) (x y : Nat → BitVec 8)
    (start remaining : Nat) (agree : ∀ i, start ≤ i → i < start + remaining →
      Discv5.NodeFind.qualifies x (a i) = Discv5.NodeFind.qualifies y (b i)) :
    Discv5.NodeFind.search a x start remaining = Discv5.NodeFind.search b y start remaining := by
  induction remaining generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.NodeFind.search, agree start (by omega) (by omega)]
    split
    · rfl
    · apply ih
      intro i low high
      exact agree i (by omega) (by omega)

theorem find_qualifies_original {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    {i : Nat} (fit : i < 442) :
    Discv5.NodeFind.qualifies (Discv5.NodeFind.X86_64.request (findCallState initial final))
        (Discv5.NodeFind.X86_64.slotData (findCallState initial final) i) =
      Discv5.NodeFind.qualifies (idBytes (decodedRecord initial enr).id) ((view initial).slots i).findView := by
  refine qualifies_congr (Discv5.NodeFind.X86_64.slotData (findCallState initial final) i)
    ((view initial).slots i).findView (Discv5.NodeFind.X86_64.request (findCallState initial final))
    (idBytes (decodedRecord initial enr).id) ?_ ?_
  · simp only [Discv5.NodeFind.X86_64.slotData, find_table_address entry run equalDone,
      view, slotView, Slot.findView]
    simpa [find_slot_address, slotAddress, view] using
      find_slot_original entry run equalDone fit (j := 104) (by decide)
  · intro j bound
    constructor
    · simp only [Discv5.NodeFind.X86_64.slotData, find_table_address entry run equalDone,
        view, slotView, Slot.findView]
      rw [node_id_at _ _ bound, BitVec.add_zero]
      simpa [find_slot_address, slotAddress, view] using
        find_slot_original entry run equalDone fit (j := j) (by omega)
    · exact find_request_original entry run equalDone bound

theorem find_search_original {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (start remaining : Nat) (bound : start + remaining ≤ 442) :
    Discv5.NodeFind.search (Discv5.NodeFind.X86_64.slotData (findCallState initial final))
        (Discv5.NodeFind.X86_64.request (findCallState initial final)) start remaining =
      Discv5.NodeFind.search (fun i => ((view initial).slots i).findView)
        (idBytes (decodedRecord initial enr).id) start remaining := by
  apply search_congr
  intro i low high
  exact find_qualifies_original entry run equalDone (by omega)

theorem find_result_original {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Discv5.NodeFind.X86_64.resultAddress (findCallState initial final) =
      ((Discv5.NodeFind.reference (fun i => ((view initial).slots i).findView)
        (idBytes (decodedRecord initial enr).id)).map (slotAddress (view initial))).getD 0 := by
  unfold Discv5.NodeFind.X86_64.resultAddress Discv5.NodeFind.reference
  rw [find_search_original entry run equalDone 0 Discv5.NodeFind.slotCount (by decide),
    find_table_address entry run equalDone]
  rw [show Discv5.NodeFind.X86_64.slotAddress (tableBase initial) = slotAddress (view initial) from
    funext (find_slot_address initial)]

end Discv5.NodeAdd.X86_64
