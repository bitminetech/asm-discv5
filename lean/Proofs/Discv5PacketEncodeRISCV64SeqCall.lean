import Proofs.Discv5PacketEncodeRISCV64SeqArgs

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (view)
open Discv5.StoreBE.RISCV64 (pointer inputValue count)

def seqPlacement (p : Placement) : StoreBE.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.ordinary⟩

def sequenceStart (linked : LinkedImage) (base : Address) (s : Machine) :=
  dispatchTo s (base + (-3024 : Address)) (sitePC linked base 99)

theorem sequence_resume (proof : Equal StoreBE.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 98))
    (width : s.regs.get? .x12 = some 8#64)
    (aligned : Sail.BitVec.access (base + (-3024 : Address)) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base 98)) =
      .ok true (put s .nextPC (fallPC linked base 98)))
    (entry : StoreBE.RISCV64.Entry (seqPlacement p) (base + (-3024 : Address)) (sequenceStart linked base s))
    (separate : ∀ a, (callerCode base).Contains a → ∀ j < 8,
      (p.physical a).toNat ≠ (p.physical (pointer s + BitVec.ofNat 64 j)).toNat) :
    let u := sequenceStart linked base s
    BodyReplay linked base stop s [(s,siteAt linked 98)] u ∧
    ∃ t trace, SequenceEffect (seqPlacement p) (base + (-3024 : Address)) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base 99) ∧ ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j : Fin 8, (view p t).byteAt (pointer s + BitVec.ofNat 64 j.val) =
        (StoreBE.ethlibEncode (inputValue s) 8)[j.val]'(by simp [j.isLt])) := by
  let u := sequenceStart linked base s
  have dst : pointer u = pointer s := by simp [pointer,u,sequenceStart,dispatchTo,read_put_other]
  have val : inputValue u = inputValue s := by simp [inputValue,u,sequenceStart,dispatchTo,read_put_other]
  have len : (StoreBE.RISCV64.output u).size = 8 := by
    simp [StoreBE.RISCV64.output,count,u,sequenceStart,dispatchTo,read_put_other,width]
  have ret : StoreBE.RISCV64.link u = sitePC linked base 99 := by
    simp [StoreBE.RISCV64.link,u,sequenceStart,dispatchTo,read_put_other,read_put]
  have sp : u.regs.get? .x2 = s.regs.get? .x2 := by simp [u,sequenceStart,dispatchTo,read_put_other]
  obtain ⟨t,tr,post⟩ := sequence_effect proof entry len
  refine ⟨transfer_path .storeSequence start pc aligned zca,t,tr,post,
    post.run.returns.trans (congrArg some ret),?_,post.sp.trans sp,?_⟩
  · intro i hi
    let a := base + BitVec.ofNat 64 i
    have own : (callerCode base).Contains a := by
      apply offset_in_region start.valid
      rw [image_extent] at hi
      change i < 534 at hi
      change i < 536
      omega
    have outside : ¬StoreBE.RISCV64.outputBacking (seqPlacement p) u (p.physical a).toNat := by
      rintro ⟨j,hj,eq⟩
      rw [len] at hj
      rw [dst] at eq
      exact separate a own j hj eq
    exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) (post.frame _ outside)).trans (start.loaded i hi)
  · intro j
    have written := post.bytes j
    rw [dst,val] at written
    exact written

end Discv5.PacketEncode.RISCV64
