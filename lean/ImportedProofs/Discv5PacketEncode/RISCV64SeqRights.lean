import ImportedProofs.Discv5PacketEncode.SeqWindow
import ImportedProofs.Discv5PacketEncode.RISCV64ClearSequence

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

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop}

open Discv5.StoreBE.RISCV64 (codeRegion output CodeLoaded LinuxBoundary link)

def sequencePC (base : Address) := base + (-3024 : Address)

structure SequenceRights (linked : LinkedImage) (base : Address) (p : Placement) (s : Machine)
    (l : Layout) (text : Address → Prop) : Prop where
  parent : ∀ a, (callerCode base).Contains a → text a
  image : CodeLoaded (seqPlacement p) (sequencePC base) (sequenceStart linked base s)
  fit : (codeRegion (sequencePC base)).Valid
  child : ∀ a, (codeRegion (sequencePC base)).Contains a → text a
  aligned : (sequencePC base).toNat % 4 = 0
  outside : ¬(codeRegion (sequencePC base)).Contains (sitePC linked base 99)
  returnAligned : Sail.BitVec.access (sitePC linked base 99) 0 = 0#1
  returnExec : p.executable (sitePC linked base 99)
  ram : LinuxBoundary (seqPlacement p) (sequenceStart linked base s)
    (codeRegion (sequencePC base)) (nativeRegion l.header)

theorem sequence_entry (w : Workspace l f i text) (unique : UniqueBacking p l f text)
    (rights : SequenceRights linked base p s l text)
    (dest : s.regs.get? .x10 = some (l.head + 607#64))
    (value : s.regs.get? .x11 = some i.sequence.toBitVec)
    (width : s.regs.get? .x12 = some 8#64)
    (sp : s.regs.get? .x2 = some f.workingSP) :
    StoreBE.RISCV64.Entry (seqPlacement p) (sequencePC base) (sequenceStart linked base s) ∧
    (∀ a, (callerCode base).Contains a → ∀ j < 8,
      (p.physical a).toNat ≠ (p.physical (pointer s + BitVec.ofNat 64 j)).toNat) := by
  let u := sequenceStart linked base s
  have d : u.regs.get? .x10 = some (l.head + 607#64) := by
    simp [u,sequenceStart,dispatchTo,read_put_other,dest]
  have v : u.regs.get? .x11 = some i.sequence.toBitVec := by
    simp [u,sequenceStart,dispatchTo,read_put_other,value]
  have n : u.regs.get? .x12 = some 8#64 := by
    simp [u,sequenceStart,dispatchTo,read_put_other,width]
  have ret : u.regs.get? .x1 = some (sitePC linked base 99) := by
    simp [u,sequenceStart,dispatchTo,read_put_other,read_put]
  have target : link u = sitePC linked base 99 := by rw [link,ret]; rfl
  have shape : output u = l.sequenceRegion := by
    rw [output,pointer,count,d,n]
    rfl
  have ram := rights.ram
  refine ⟨⟨rights.image,read_put _ _ _,?_,?_,?_,?_,?_,rights.fit,?_,?_,rights.aligned,
    ⟨f.workingSP,?_,w.stack.call_alignment.2.1⟩,?_,?_,?_,?_⟩,?_⟩
  · rw [pointer,d]; rfl
  · rw [inputValue,v]; rfl
  · rw [count,n]; rfl
  · rw [target]; exact ret
  · rw [shape]; exact le_rfl
  · rw [shape]; exact w.sequence_window.1
  · rw [shape]; exact w.sequence_separate rights.child
  · simp [sequenceStart,dispatchTo,read_put_other,sp]
  · rw [target]; exact rights.returnAligned
  · rw [target]; exact rights.returnExec
  · rw [target]; exact rights.outside
  · rw [shape]
    have sub := w.sequence_window.2
    exact ⟨ram.user,ram.profile,ram.fetchRAM,
      fun t kept frame q h => ram.storeRAM t kept frame q (sub _ h),
      ram.execGrant,fun q h => ram.writeGrant q (sub _ h),
      ram.codeOrdinary,fun q h => ram.outputOrdinary q (sub _ h),
      fun x y hx hy => ram.disjoint x y hx (sub _ hy),
      fun x y hx hy => ram.distinct x y (sub _ hx) (sub _ hy)⟩
  · have addr : pointer s = l.head + 607#64 := by rw [pointer,dest]; rfl
    rw [addr]
    intro q h j hj eq
    have shared : (packetScope l f text).shared q := .inl (rights.parent _ h)
    have own : (packetScope l f text).exclusive _ :=
      .inr (.inl (w.sequence_window.2 _ (w.sequence_byte j hj)))
    exact w.separate q ((unique _ (.inl shared) _ own eq).symm ▸ own) shared

end Discv5.PacketEncode.RISCV64
