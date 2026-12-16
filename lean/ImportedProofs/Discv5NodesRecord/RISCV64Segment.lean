import ImportedProofs.Discv5NodesRecord.Footprint
import ImportedProofs.Discv5NodesRecord.RISCV64Returned

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.Bucket.RISCV64 (slotAddress)
open Discv5.LogDistance.RISCV64 (granulesAt Encoding)
open Discv5.OnAddNode (SpanIn)

set_option maxHeartbeats 3300000
def savedSlots (s : Machine) : List (Address × Nat) :=
  [(slotAddress s 0,8),
      (slotAddress s 1,8),
      (slotAddress s 2,8),
      (slotAddress s 3,8),
      (slotAddress s 4,8),
      (slotAddress s 5,8),
      (slotAddress s 6,8),
      (slotAddress s 7,8),
      (slotAddress s 8,8),
      (slotAddress s 9,8),
      (slotAddress s 10,8),
      (slotAddress s 11,8),
      (slotAddress s 12,8)]

theorem saved_inside (e : Entry l p base s linked) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  have region : stack s = l.saved := by
    rw [stack,e.header.sp,Layout.saved,e.header.target]; rfl
  rw [← region] at outer
  have saved := outer
  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact (SpanIn.offset (i := 0) saved.1 (by decide : 0+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 8) saved.1 (by decide : 8+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 16) saved.1 (by decide : 16+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 24) saved.1 (by decide : 24+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 32) saved.1 (by decide : 32+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 40) saved.1 (by decide : 40+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 48) saved.1 (by decide : 48+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 56) saved.1 (by decide : 56+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 64) saved.1 (by decide : 64+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 72) saved.1 (by decide : 72+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 80) saved.1 (by decide : 80+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 88) saved.1 (by decide : 88+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 96) saved.1 (by decide : 96+8 ≤ 112)).includeIn outer

def fetchOf (base : Address) (i : SiteIndex) :=
  granulesAt (if i.val = 0 then base else sitePC base i) (siteAt i).encoding

private theorem site_granules {i : SiteIndex} (fit : (callerCode base).Valid) :
    ∀ g ∈ fetchOf base i, SpanIn (callerCode base) g := by
  have pc : (if i.val = 0 then base else sitePC base i) = sitePC base i := by
    split
    · rename_i zero
      have h : i = 0 := Fin.ext zero
      subst i
      exact (BitVec.add_zero base).symm
    · rfl
  have room : (siteAt i).offset + 4 ≤ 444 :=
    (by decide +kernel : ∀ j : SiteIndex, (siteAt j).offset + 4 ≤ 444) i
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


structure Safe (l : Layout) (base : Address) (xs : List Access) : Prop where
  fetch : ∀ ev ∈ xs, ∀ g ∈ ev.granules, SpanIn (callerCode base) g
  read : ∀ x ∈ xs.filterMap Access.read, WrapperRead l x
  write : ∀ x ∈ xs.filterMap Access.write, WrapperWrite l x

theorem Safe.block (e : Entry l p base s linked) {xs : List Access}
    (sites : List SiteIndex) (reads writes : List (Address × Nat))
    (pcs : xs.map Access.granules = sites.map (fetchOf base))
    (inputs : xs.filterMap Access.read = reads) (outputs : xs.filterMap Access.write = writes)
    (rs : ∀ x ∈ reads, WrapperRead l x) (ws : ∀ x ∈ writes, WrapperWrite l x) :
    Safe l base xs := by
  refine ⟨?_,inputs.symm ▸ rs,outputs.symm ▸ ws⟩
  intro ev hit
  have mem := List.mem_map_of_mem (f := Access.granules) hit
  rw [pcs] at mem
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact site_granules e.header.save.callerValid

theorem Safe.append {xs ys : List Access} (a : Safe l base xs) (b : Safe l base ys) :
    Safe l base (xs ++ ys) := by
  constructor <;> simp only [List.filterMap_append,List.forall_mem_append]
  · exact ⟨a.fetch,b.fetch⟩
  · exact ⟨a.read,b.read⟩
  · exact ⟨a.write,b.write⟩

theorem Safe.nil : Safe l base [] := by constructor <;> simp

end Discv5.NodesRecord.RISCV64
