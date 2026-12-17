import ImportedProofs.Discv5OnPong.Move
import ImportedProofs.Discv5OnPong.ARM64ActionPost
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

structure CopyMapping (s : State) (image : Address → Prop) : Prop where
  loaded : Copy.ARM64.ImageLoaded s.pc s.mem
  valid : Region.Valid ⟨s.pc,48⟩
  text : ∀ q, (⟨s.pc,48⟩ : Region).Contains q → image q
  external : ¬ Copy.ARM64.Within s.pc 48 (Copy.ARM64.continuation s)
  aligned : (Copy.ARM64.continuation s).toNat % 4 = 0
  resume : s.mem.canExec (Copy.ARM64.continuation s) 4 = true
  write : s.mem.canWrite (s.readReg64 .x0) (Copy.ARM64.size s) = true
  read : s.mem.canRead (s.readReg64 .x1) (Copy.ARM64.size s) = true

structure CopyArgs (dst fromAddr : Word) (n : Nat) (s : State) : Prop where
  ptr : Copy.ARM64.destination s = dst
  src : Copy.ARM64.source s = fromAddr
  length : Copy.ARM64.size s = n

namespace CopyArgs
variable {u : State} {back fromAddr : Word} {off : Nat}
variable (h : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n) (v : l.Valid d) (bound : Bounds l code)
include h


include mv in
theorem enter (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .copy) back)
    (m : CopyMapping u code) :
    Copy.ARM64.Entry u := by
  have v := o.before.valid
  have src : Region.Valid ⟨Copy.ARM64.source u,Copy.ARM64.size u⟩ := by
    rw [h.src,h.length]; exact mv.input.1
  have dst : Region.Valid ⟨Copy.ARM64.destination u,Copy.ARM64.size u⟩ := by
    rw [h.ptr,h.length]; exact (mv.output v).1
  refine ⟨⟨⟨m.loaded,call.live,m.external⟩,rfl,m.write,m.read,?_,?_⟩,m.valid,src,dst,(call.bounds o).2.1,m.aligned,m.resume⟩
  · intro q codeHit hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    rw [h.ptr,h.length] at inside
    exact mv.text v o.envelope m.text q (MsgFinish.ARM64.within_implies_contains m.valid codeHit) inside
  · intro q read hit
    have inside := MsgFinish.ARM64.within_implies_contains dst hit
    have source := MsgFinish.ARM64.within_implies_contains src read
    rw [h.ptr,h.length] at inside
    rw [h.src,h.length] at source
    exact mv.apart v q ⟨source,inside⟩

include mv v in
theorem effect {xs} (entry : Copy.ARM64.Entry u)
    (run : Copy.ARM64.Completed u t xs) :
    Copied l (reserve l code) (baseAt l d off) fromAddr n u.mem t.mem := by
  have safe := ARM64.discv5_copy.equal.memorySafety u t xs entry run
  have written := ARM64.discv5_copy.equal.reference u t xs entry run
  rw [h.ptr,h.src,h.length] at written
  refine ⟨written.2,?_⟩
  intro q _ miss
  apply Crypto.ARM64.Imported.read8_of_cell
  apply safe.2.1
  rw [h.ptr,h.length]
  exact fun hit => miss (MsgFinish.ARM64.within_implies_contains
    (region := ⟨(baseAt l d off),n⟩) (mv.output v).1 hit)

end CopyArgs
end Discv5.OnPong.ARM64
