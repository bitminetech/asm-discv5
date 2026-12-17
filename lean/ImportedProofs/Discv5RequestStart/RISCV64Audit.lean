import ImportedProofs.Discv5RequestStart.RISCV64Stream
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

open PacketEncode (SameBytes)

inductive Audit (c : Driver p base l i a code initial) :
    RequestStart.Op → Machine → Event → Machine → Prop where
  | body {s t part} (same : SameBytes (ramView p s) (ramView p t) l.actions) :
      Audit c (.body part) s (.body (localTrace base initial l part)) t
  | clear {s u t j ys}
      (whereAt : Pinned p base l a code initial j.val (sitePC base 31) s)
      (args : u = (clearCall s base (record l j.val).base))
      (entry : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u)
      (run : Zero.RISCV64.Completed (childPC base .zero) u t ys)
      (same : SameBytes (ramView p s) (ramView p t) l.actions)
      : Audit c (.clear j) s (.clear (clearEvents base) ys) t
  | node {s u t j ys}
      (whereAt : Pinned p base l a code initial j.val (sitePC base 34) s)
      (args : u = (nodeCall s base (record l j.val).base a.node))
      (entry : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (same : SameBytes (ramView p s) (ramView p t) l.actions)
      : Audit c (.node j) s (.node (nodeEvents base) ys) t
  | message {s u t j ys}
      (whereAt : Pinned p base l a code initial j.val (sitePC base 57) s)
      (data : Buffer (selectSlot l j) i j (message l a (ramView p initial)) (ramView p (messageCall s base l.scratch.base (record l j.val).base)))
      (args : u = (messageCall s base l.scratch.base (record l j.val).base))
      (entry : RequestMessage.RISCV64.Entry p u (childPC base .message))
      (run : RequestMessage.RISCV64.Completed (childPC base .message) u t ys)
      (same : SameBytes (ramView p s) (ramView p t) l.actions)
      : Audit c (.message j) s (.message (messageEvents base) ys) t
  | send {s u t j ys}
      (whereAt : Pinned p base l a code initial j.val (sitePC base 60) s)
      (args : u = (sendCall s base l.scratch.base (record l j.val).base))
      (entry : SendMessage.RISCV64.Interface (c j) u)
      (run : SendMessage.RISCV64.Execution (c j) u ys t)
      (target : (c j).base = childPC base .send)
      (stop : (c j).stop = (sitePC base 64))
      (out : Sent (selectSlot l j) (packet l a i (ramView p initial)) code (ramView p s) (ramView p t))
      (safe : SendMessage.RISCV64.Protected (c j) u ys)
      (race : SendMessage.RISCV64.RaceFree (c j) u t ys)
      : Audit c (.send j) s (.send (sendEvents base) ys) t
  | nonce {s u t j ys}
      (whereAt : Pinned p base l a code initial j.val (sitePC base 64) s)
      (result : s.regs.get? .x10 = some l.nonce.base)
      (args : u = (nonceCall s base l.nonce.base (record l j.val).base))
      (entry : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (same : SameBytes (ramView p s) (ramView p t) l.actions)
      : Audit c (.nonce j) s (.nonce (nonceEvents base) ys) t

variable {c : Driver p base l i a code initial}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial l part) t)
    (same : SameBytes (ramView p s) (ramView p t) l.actions) (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩


end Discv5.RequestStart.RISCV64
