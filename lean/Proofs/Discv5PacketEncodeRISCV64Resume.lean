import Proofs.Discv5PacketEncodeRISCV64Transfer
import Proofs.Discv5PacketEncodeRISCV64Copy
import Proofs.Discv5NodeAddRISCV64CopyBoundary

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

def copyStart (linked : LinkedImage) (base : Address) (k : Transfer) (s : Machine) :=
  dispatchTo s (base + (-3216 : Address)) (sitePC linked base k.resume)

theorem copy_resume (proof : Equal Copy.RISCV64.requirements) {k : Transfer}
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base k.site))
    (target : k.offset linked = -3216)
    (aligned : Sail.BitVec.access (k.target linked base) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base k.site)) =
      .ok true (put s .nextPC (fallPC linked base k.site)))
    (entry : Copy.RISCV64.Entry (copyPlacement p) (base + (-3216 : Address)) (copyStart linked base k s))
    (separate : ∀ a, (callerCode base).Contains a → ∀ j < (count s).toNat,
      (p.physical a).toNat ≠ (p.physical (pointer s + BitVec.ofNat 64 j)).toNat) :
    let u := copyStart linked base k s
    BodyReplay linked base stop s [(s,siteAt linked k.site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (base + (-3216 : Address)) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base k.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (pointer s + count s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j < (count s).toNat, (view p t).byteAt (pointer s + BitVec.ofNat 64 j) =
        (view p s).byteAt (sourcePointer s + BitVec.ofNat 64 j)) := by
  have jump := transfer_path k start pc aligned zca
  rw [Transfer.target,target] at jump
  let u := copyStart linked base k s
  have dst : pointer u = pointer s := by
    simp [pointer,u,copyStart,dispatchTo,read_put_other]
  have src : sourcePointer u = sourcePointer s := by
    simp [sourcePointer,u,copyStart,dispatchTo,read_put_other]
  have len : count u = count s := by simp [count,u,copyStart,dispatchTo,read_put_other]
  have ret : Copy.RISCV64.link u = sitePC linked base k.resume := by
    simp [Copy.RISCV64.link,u,copyStart,dispatchTo,read_put_other,read_put]
  have sp : u.regs.get? .x2 = s.regs.get? .x2 := by
    simp [u,copyStart,dispatchTo,read_put_other]
  obtain ⟨t,tr,post⟩ := copy_effect proof entry
  have cursor : t.regs.get? .x10 = some (pointer u + count u) := post.cursor
  rw [dst,len] at cursor
  refine ⟨jump,t,tr,post,post.run.returns.trans (congrArg some ret),?_,cursor,post.sp.trans sp,?_⟩
  · intro i hi
    let a := base + BitVec.ofNat 64 i
    have own : (callerCode base).Contains a := by
      apply offset_in_region start.valid
      rw [image_extent] at hi
      change i < 534 at hi
      change i < 536
      omega
    have outside : ¬Copy.RISCV64.outputBacking (copyPlacement p) u (p.physical a).toNat := by
      rintro ⟨j,hj,eq⟩
      change j < (count u).toNat at hj
      rw [len] at hj
      rw [dst] at eq
      exact separate a own j hj eq
    have eq := post.frame _ outside
    exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (start.loaded i hi)
  · have written : ∀ j < (count u).toNat, (view p t).byteAt (pointer u + BitVec.ofNat 64 j) =
        (view p s).byteAt (sourcePointer u + BitVec.ofNat 64 j) := post.bytes
    rw [len,dst,src] at written
    exact written

end Discv5.PacketEncode.RISCV64
