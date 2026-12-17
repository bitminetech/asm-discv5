import ImportedProofs.Discv5OnFindNode.ARM64Identity

namespace Discv5.LogDistance.ARM64
open Arm64 Discv5.Baseline

structure FindMapping (s : State) (imageCode : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → imageCode q
  loaded : ImageLoaded s.pc s.mem
  codeExtent : (code s).Valid
  leftReadable : ∀ i < 4,
    s.mem.canRead ((leftBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  rightReadable : ∀ i < 4,
    s.mem.canRead ((rightBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  returnOutside : ¬ (code s).Contains (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true

end Discv5.LogDistance.ARM64

namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

structure LogArgs (l : Layout) (i : Input) (j : Nat) (s : State) : Prop extends AtChild l s where
  left : s.readReg64 (.gpr 0#5) = l.state + 72#64
  right : s.readReg64 (.gpr 1#5) = memberAt l j
  fit : j < 442
  activeSlot : active i j
  nodes : Routing l i s.mem

namespace LogArgs
variable (h : LogArgs l i j s)
include h

theorem enter (o : Start l i d code initial)
    (m : LogDistance.ARM64.FindMapping s code) :
    LogDistance.ARM64.Entry s := by
  have v := o.before.valid
  refine ⟨h.live,m.loaded,m.codeExtent,?_,?_,m.leftReadable,m.rightReadable,?_,
    m.returnOutside,m.returnAligned,m.returnExec⟩
  · rw [LogDistance.ARM64.leftBuffer,h.left]; exact local_valid v
  · rw [LogDistance.ARM64.rightBuffer,h.right]; exact peer_valid v h.fit
  · rw [h.sp]; exact o.envelope.aligned v

theorem returned {xs} (checked : Equal LogDistance.ARM64.requirements)
    (entry : LogDistance.ARM64.Entry s) (run : LogDistance.ARM64.Completed s t xs) :
    t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (distance i j) := by
  have result := checked.reference s t xs entry run
  simp only [LogDistance.ARM64.leftBuffer,LogDistance.ARM64.rightBuffer] at result
  rw [h.left,h.right,identity_value h.nodes.localId,
    identity_value (h.nodes.peerId j h.fit h.activeSlot)] at result
  exact result

end LogArgs
end Discv5.OnFindNode.ARM64
