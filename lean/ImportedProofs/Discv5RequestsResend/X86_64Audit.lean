import ImportedProofs.Discv5RequestsResend.X86_64Stream
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

open PacketEncode (SameBytes)

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) :
    RequestsResend.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions) :
      Audit auth c (.body part) s (.body (localTrace initial l part)) t
  | node {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.rip 16) s)
      (args : u = (nodeCall initial.rip s))
      (entry : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) u)
      (run : Requirements.ByteEqual.X86_64.Completed u t ys)
      (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions)
      : Audit auth c (.node j) s (.node (nodeEvents initial.rip (l.sp+8#64)) ys) t
  | endpoint {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.rip 22) s)
      (args : u = (endpointCall initial.rip s))
      (entry : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) u)
      (run : Requirements.ByteEqual.X86_64.Completed u t ys)
      (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions)
      : Audit auth c (.endpoint j) s (.endpoint (endpointEvents initial.rip (l.sp+8#64)) ys) t
  | message {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.rip 28) s)
      (data : Buffer (selectSlot l j) (feed l (byteView initial.mem) a i j.val) j (wireAt (byteView initial.mem) l j.val) (byteView (messageCall initial.rip s).mem))
      (args : u = (messageCall initial.rip s))
      (entry : RequestMessage.X86_64.Entry auth u)
      (run : RequestMessage.X86_64.completed u t ys)
      (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions)
      : Audit auth c (.message j) s (.message (messageEvents initial.rip (l.sp+8#64)) ys) t
  | send {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.rip 31) s)
      (args : u = (sendCall initial.rip s))
      (entry : SendMessage.X86_64.Interface (c j) u)
      (run : SendMessage.X86_64.Execution (c j) u ys t)
      (target : (c j).base = childPC initial.rip .send)
      (stop : (c j).stop = (sitePC initial.rip 35))
      (out : Sent (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) code (byteView s.mem) (byteView t.mem))
      (safe : SendMessage.X86_64.Protected (c j) u ys)
      (race : SendMessage.X86_64.RaceFree (c j) u t ys)
      : Audit auth c (.send j) s (.send (sendEvents initial.rip (l.sp+8#64)) ys) t
  | nonce {s u t j ys}
      (whereAt : Pinned l a code initial j.val (sitePC initial.rip 35) s)
      (result : s.regs.rax = l.nonce.base)
      (args : u = (nonceCall initial.rip s))
      (entry : Copy.X86_64.Entry (copyAuthority auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions)
      : Audit auth c (.nonce j) s (.nonce (nonceEvents initial.rip (l.sp+8#64)) ys) t

variable {c : Driver l i a code initial}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial l part) t)
    (same : SameBytes (byteView s.mem) (byteView t.mem) l.actions) (done : post t) :
    Total (Step c) (Audit auth c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body same) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩


end Discv5.RequestsResend.X86_64
