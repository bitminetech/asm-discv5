import Requirements.Discv5RLPUIntARM64
import ImportedProofs.Discv5NodesSend.ARM64Write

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

variable {a : Id} {value : Word}

structure AtChild (l : Layout) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = level l
  live : s.status = .Running

theorem AtChild.align (h : AtChild l s) (g : Space l i r code) : s.sp.toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 96 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

structure ScalarArgs (l : Layout) (a : Id) (value : Word) (s : State) : Prop extends AtChild l s where
  ptr : s.readReg64 .x0 = atField l a.length
  valueEq : RLPUInt.ARM64.length s = value

theorem ScalarArgs.output (h : ScalarArgs l a value s) :
    RLPUInt.ARM64.output s = ⟨atField l a.length,(RLPUInt.reference value).length⟩ := by
  rw [RLPUInt.ARM64.output,RLPUInt.ARM64.result,h.ptr,h.valueEq]

structure ScalarMapping (s : State) (image : Address → Prop) : Prop where
  loaded : RLPUInt.ARM64.ImageLoaded s.pc s.mem
  valid : (RLPUInt.ARM64.code s).Valid
  text : ∀ q, (RLPUInt.ARM64.code s).Contains q → image q
  write : ∀ j < (RLPUInt.ARM64.output s).size,
    s.mem.canWrite ((RLPUInt.ARM64.output s).base + BitVec.ofNat 64 j) 1 = true
  aligned : (RLPUInt.ARM64.continuation s).toNat % 4 = 0
  outside : ¬ (RLPUInt.ARM64.code s).Contains (RLPUInt.ARM64.continuation s)
  resume : s.mem.canExec (RLPUInt.ARM64.continuation s) 4 = true

theorem scalar_entry (g : Space l i r code) (h : ScalarArgs l a value s)
    (grant : Slice l code a (RLPUInt.reference value)) (m : ScalarMapping s code) :
    RLPUInt.ARM64.Entry s := by
  refine ⟨h.live,m.loaded,?_,?_,m.valid,?_,m.write,h.align g,m.aligned,m.outside,m.resume⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text

end Discv5.NodesSend.ARM64
