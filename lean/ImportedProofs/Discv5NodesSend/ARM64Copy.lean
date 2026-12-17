import ImportedProofs.Discv5NodesSend.Transfer
import ImportedProofs.Discv5NodesSend.ARM64Record

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {rec : Record} {a : Id}

structure CopyMapping (s : State) (image : Address → Prop) : Prop where
  loaded : Copy.ARM64.ImageLoaded s.pc s.mem
  valid : Region.Valid ⟨s.pc,48⟩
  text : ∀ q, (⟨s.pc,48⟩ : Region).Contains q → image q
  external : ¬ Copy.ARM64.Within s.pc 48 (Copy.ARM64.continuation s)
  aligned : (Copy.ARM64.continuation s).toNat % 4 = 0
  resume : s.mem.canExec (Copy.ARM64.continuation s) 4 = true
  write : s.mem.canWrite (s.readReg64 .x0) (Copy.ARM64.size s) = true
  read : s.mem.canRead (s.readReg64 .x1) (Copy.ARM64.size s) = true

structure CopyArgs (l : Layout) (a : Id) (rec : Record) (s : State) : Prop extends AtChild l s where
  ptr : Copy.ARM64.destination s = atField l a.length
  src : Copy.ARM64.source s = rec.ptr l
  count : s.readReg64 .x2 = rec.size
  lease : Lease l s.mem rec

namespace CopyArgs
variable (h : CopyArgs l a rec s) (g : Space l i r code) (out : Slice l code a rec.bytes)
include h

theorem length : Copy.ARM64.size s = rec.bytes.length := by
  rw [Copy.ARM64.size,h.count,h.lease.size_eq]

include g out in
theorem enter (m : CopyMapping s code) :
    Copy.ARM64.Entry s := by
  have src : Region.Valid ⟨Copy.ARM64.source s,Copy.ARM64.size s⟩ := by
    rw [h.src,h.length]; exact (h.lease.source g.inner.valid).1
  have dst : Region.Valid ⟨Copy.ARM64.destination s,Copy.ARM64.size s⟩ := by
    rw [h.ptr,h.length]; exact out.inside.1
  refine ⟨⟨⟨m.loaded,h.live,m.external⟩,rfl,m.write,m.read,?_,?_⟩,m.valid,src,dst,h.align g,m.aligned,m.resume⟩
  · intro q codeHit hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    rw [h.ptr,h.length] at inside
    exact out.text _ (m.text q (MsgFinish.ARM64.within_implies_contains m.valid codeHit)) inside
  · intro q read hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    have source := MsgFinish.ARM64.within_implies_contains src read
    rw [h.ptr,h.length] at inside
    rw [h.src,h.length] at source
    exact h.lease.separate g.inner.valid out q source inside

include out in
theorem effect {xs} (entry : Copy.ARM64.Entry s)
    (run : Copy.ARM64.Completed s t xs) :
    t.readReg64 .x0 = atField l (a ++ rec.bytes).length ∧
    Appended l code a rec.bytes s.mem t.mem := by
  have safe := links.copy.memorySafety s t xs entry run
  have written := links.copy.reference s t xs entry run
  rw [h.ptr,h.src,h.length,h.lease.data] at written
  refine ⟨?_,copied written.2,?_⟩
  · rw [← advance]; exact written.1
  · intro q _ _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    apply safe.2.1
    rw [h.ptr,h.length]
    exact fun hit => miss (MsgFinish.ARM64.within_implies_contains
      (region := ⟨atField l a.length,rec.bytes.length⟩) out.inside.1 hit)

end CopyArgs
end Discv5.NodesSend.ARM64
