import ImportedProofs.Discv5RequestStart.RISCV64Number
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem Pinned.kind_store (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 43) s)
    (host : typedGrants p base (link initial) (record l j.val).base a.kind s) :
    BodyReplay base (link initial) s (typedTrace base (record l j.val).base)
      (typed p base (record l j.val).base a.kind s) ∧
    Classified l code j a.kind (ramView p s) (ramView p (typed p base (record l j.val).base a.kind s)) ∧
    Pinned p base l a code initial j.val (sitePC base 50) (typed p base (record l j.val).base a.kind s) := by
  have patch := kind_patch (l := l) (j := j) (code := code) base a.kind s o.space o.linear
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · exact typed_run h.pc h.slot h.kind host
  · apply h.carry _ _ loan
    · unfold typed
      apply carry8
      apply Carry.advance _ _ _ _ (by decide)
      apply carry8
      apply Carry.advance _ _ _ _ (by decide)
      apply carry8
      apply carry8
      apply Carry.advance _ _ _ _ (by decide)
      exact .refl _
    · rw [← pc_add base 49 50 (BitVec.ofNat 64 (siteAt 49).encoding.width) rfl]; apply pc8

theorem Pinned.distances_store (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 53) s)
    (host : packedGrants p base (link initial) (record l j.val).base a.count a.distances s) :
    BodyReplay base (link initial) s (packedTrace base (record l j.val).base)
      (packed p base (record l j.val).base a.count a.distances s) ∧
    Distances l code j a.count a.distances (ramView p s) (ramView p (packed p base (record l j.val).base a.count a.distances s)) ∧
    Pinned p base l a code initial j.val (sitePC base 57) (packed p base (record l j.val).base a.count a.distances s) := by
  have patch := distances_patch (l := l) (j := j) (code := code) base a.count a.distances s o.space o.linear
  have loan := (patch.result o.space).1.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · exact packed_run h.pc h.slot h.count h.dist host
      (o.slot_align j 140 4 (by decide) (by decide) (by decide))
      (o.slot_align j 144 2 (by decide) (by decide) (by decide))
  · apply h.carry _ _ loan
    · unfold packed
      apply carry16
      apply Carry.advance _ _ _ _ (by decide)
      apply carry32
      apply carry8
      exact .refl _
    · rw [← pc_add base 56 57 (BitVec.ofNat 64 (siteAt 56).encoding.width) rfl]; apply pc16


end Discv5.RequestStart.RISCV64
