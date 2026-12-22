import ImportedProofs.Discv5RequestsResend.ARM64Stream
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

open PacketEncode (SameBytes)

inductive Audit (c : Driver l i a code initial) :
    RequestsResend.Op → State → Event → State → Prop where
  | body {s t part} (same : SameBytes s.mem t.mem l.actions)
      (perm : ∀ q, t.mem.perm q = s.mem.perm q) :
      Audit c (.body part) s (.body (localTrace initial l part)) t
  | node {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.pc 21) s)
      (args : u = (nodeCall initial.pc s))
      (entry : Requirements.ByteEqual.ARM64.Entry u)
      (run : Requirements.ByteEqual.ARM64.Completed u t ys)
      (same : SameBytes s.mem t.mem l.actions)
      : Audit c (.node j) s (.node (nodeEvents initial.pc) ys) t
  | endpoint {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.pc 26) s)
      (args : u = (endpointCall initial.pc s))
      (entry : Requirements.ByteEqual.ARM64.Entry u)
      (run : Requirements.ByteEqual.ARM64.Completed u t ys)
      (same : SameBytes s.mem t.mem l.actions)
      : Audit c (.endpoint j) s (.endpoint (endpointEvents initial.pc) ys) t
  | message {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.pc 31) s)
      (data : Buffer (selectSlot l j) (feed l initial.mem a i j.val) j (wireAt initial.mem l j.val) (messageCall initial.pc s).mem)
      (args : u = (messageCall initial.pc s))
      (entry : RequestMessage.ARM64.Entry u)
      (run : RequestMessage.ARM64.completed u t ys)
      (same : SameBytes s.mem t.mem l.actions)
      : Audit c (.message j) s (.message (messageEvents initial.pc) ys) t
  | send {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.pc 34) s)
      (args : u = (sendCall initial.pc s))
      (entry : SendMessage.ARM64.Interface (c j) u)
      (run : SendMessage.ARM64.Execution (c j) u ys t)
      (target : (c j).base = childPC initial.pc .send)
      (stop : (c j).stop = (sitePC initial.pc 38))
      (out : Sent (selectSlot l j) ((issue l initial.mem a i j).input) code s.mem t.mem)
      (safe : SendMessage.ARM64.Protected (c j) u ys)
      (race : SendMessage.ARM64.RaceFree (c j) u t ys)
      : Audit c (.send j) s (.send (sendEvents initial.pc) ys) t
  | nonce {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.pc 38) s)
      (result : s.readReg64 .x0 = l.nonce.base)
      (args : u = (nonceCall initial.pc s))
      (entry : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys)
      (same : SameBytes s.mem t.mem l.actions)
      : Audit c (.nonce j) s (.nonce (nonceEvents initial.pc) ys) t

variable {c : Driver l i a code initial}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial l part) t)
    (perm : ∀ q, t.mem.perm q = s.mem.perm q)
    (same : SameBytes s.mem t.mem l.actions) (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same perm) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩


end Discv5.RequestsResend.ARM64
