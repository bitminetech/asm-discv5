import ImportedProofs.Discv5RequestDispatch.Transfer
import ImportedProofs.Discv5RequestDispatch.ARM64Sent

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

variable {code : Address → Prop} {dst fromAddr : Word} {n : Nat}

structure CopyMapping (s : State) (image : Address → Prop) : Prop where
  loaded : Copy.ARM64.ImageLoaded s.pc s.mem
  valid : Region.Valid ⟨s.pc,48⟩
  text : ∀ q, (⟨s.pc,48⟩ : Region).Contains q → image q
  external : ¬ Copy.ARM64.Within s.pc 48 (Copy.ARM64.continuation s)
  aligned : (Copy.ARM64.continuation s).toNat % 4 = 0
  resume : s.mem.canExec (Copy.ARM64.continuation s) 4 = true
  write : s.mem.canWrite (s.readReg64 .x0) (Copy.ARM64.size s) = true
  read : s.mem.canRead (s.readReg64 .x1) (Copy.ARM64.size s) = true

structure CopyArgs (l : Layout) (dst fromAddr : Word) (n : Nat) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = l.sp
  live : s.status = .Running
  ptr : Copy.ARM64.destination s = dst
  src : Copy.ARM64.source s = fromAddr
  length : Copy.ARM64.size s = n

namespace CopyArgs
variable (h : CopyArgs l dst fromAddr n s) (d : Transfer l dst fromAddr n) (g : Space l i code)
include h

include g d in
theorem enter (m : CopyMapping s code) :
    Copy.ARM64.Entry s := by
  have src : Region.Valid ⟨Copy.ARM64.source s,Copy.ARM64.size s⟩ := by
    rw [h.src,h.length]; exact d.input
  have dst : Region.Valid ⟨Copy.ARM64.destination s,Copy.ARM64.size s⟩ := by
    rw [h.ptr,h.length]; exact d.output.1
  refine ⟨⟨⟨m.loaded,h.live,m.external⟩,rfl,m.write,m.read,?_,?_⟩,m.valid,src,dst,by rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl,m.aligned,m.resume⟩
  · intro q codeHit hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    rw [h.ptr,h.length] at inside
    exact d.text g m.text q (MsgFinish.ARM64.within_implies_contains m.valid codeHit) inside
  · intro q read hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    have source := MsgFinish.ARM64.within_implies_contains src read
    rw [h.ptr,h.length] at inside
    rw [h.src,h.length] at source
    exact d.apart q ⟨source,inside⟩

include d in
theorem effect {xs} (entry : Copy.ARM64.Entry s)
    (run : Copy.ARM64.Completed s t xs) :
    Copied l code dst fromAddr n s.mem t.mem := by
  have safe := ARM64.discv5_copy.equal.memorySafety s t xs entry run
  have written := ARM64.discv5_copy.equal.reference s t xs entry run
  rw [h.ptr,h.src,h.length] at written
  refine ⟨written.2,?_⟩
  intro q _ miss
  apply Crypto.ARM64.Imported.read8_of_cell
  apply safe.2.1
  rw [h.ptr,h.length]
  exact fun hit => miss (MsgFinish.ARM64.within_implies_contains
    (region := ⟨dst,n⟩) d.output.1 hit)

end CopyArgs

end Discv5.RequestDispatch.ARM64
