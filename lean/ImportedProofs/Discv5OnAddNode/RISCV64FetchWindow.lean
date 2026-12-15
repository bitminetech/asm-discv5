import ImportedProofs.Discv5OnAddNode.RISCV64Footprint

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

open Discv5.LogDistance.RISCV64 (granulesAt Encoding)

def History.sitesSeen : History → List SiteIndex
  | .oversized => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
  | .rejected _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
  | .routed _ _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]

def fetchOf (base : Address) (i : SiteIndex) :=
  granulesAt (if i.val = 0 then base else sitePC base i) (siteAt i).encoding

theorem fetch_sequence (history : History) :
    (history.wrapper l s base).map Access.granules = history.sitesSeen.map (fetchOf base) := by
  cases history <;> rfl

private theorem site_granules {i : SiteIndex} (fit : (callerCode base).Valid) :
    ∀ g ∈ fetchOf base i, SpanIn (callerCode base) g := by
  have pc : (if i.val = 0 then base else sitePC base i) = sitePC base i := by
    split
    · rename_i zero
      have h : i = 0 := Fin.ext zero
      subst i
      exact (BitVec.add_zero base).symm
    · rfl
  have room : (siteAt i).offset + 4 ≤ 172 :=
    (by decide +kernel : ∀ j : SiteIndex, (siteAt j).offset + 4 ≤ 172) i
  have span : SpanIn (callerCode base) (sitePC base i,4) :=
    SpanIn.offset (i := (siteAt i).offset) fit room
  have lo : SpanIn (callerCode base) (sitePC base i,2) :=
    fun j h => span j (Nat.lt_trans h (by decide : 2 < 4))
  have hi : SpanIn (callerCode base) (sitePC base i+2#64,2) := by
    intro j hj
    change j < 2 at hj
    change (callerCode base).Contains (sitePC base i+2#64+BitVec.ofNat 64 j)
    rw [BitVec.add_assoc,show 2#64 = BitVec.ofNat 64 2 from rfl,← BitVec.ofNat_add]
    exact span (2+j) (by change 2+j < 4; omega)
  rw [fetchOf,pc]
  unfold granulesAt
  split
  · simpa only [List.forall_mem_singleton] using span
  · cases (siteAt i).encoding <;>
      simp [lo,hi]

theorem wrapper_fetch (e : Entry l p base s linked) (history : History) :
    ∀ ev ∈ history.wrapper l s base, ∀ g ∈ ev.granules, SpanIn (callerCode base) g := by
  intro ev hit
  have mem := List.mem_map_of_mem (f := Access.granules) hit
  rw [fetch_sequence] at mem
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact site_granules e.header.save.callerValid

end Discv5.OnAddNode.RISCV64
