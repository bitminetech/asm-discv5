import ImportedProofs.Discv5SendMessage.ARM64Invoke
import ImportedProofs.Discv5SendMessage.FindScope

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

def FindArgs (s : State) (l : Layout) :=
  s.readReg64 .x0 = l.scratch.base ∧ s.readReg64 .x1 = l.target.base ∧ s.readReg64 .x2 = l.endpoint.base

def SendArgs (s : State) (l : Layout) :=
  s.readReg64 .x0 = l.scratch.base ∧ s.readReg64 .x1 = l.endpoint.base

theorem stage_find {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendFind initial.pc s
    Replay initial.pc (continuation initial) s (findTrace initial.pc) t ∧
    FieldCall s t l .find initial.pc 27 code ∧ FindArgs t l := by
  have path := send_find entry cur
  refine ⟨path,⟨rfl,rfl,cur.live,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩,live.work,live.peer,live.endpoint⟩

theorem stage_send {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 82 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSend initial.pc s
    Replay initial.pc (continuation initial) s (sendTrace initial.pc) t ∧
    FieldCall s t l .send initial.pc 85 code ∧ SendArgs t l := by
  have path := send_send entry cur
  refine ⟨path,⟨rfl,rfl,cur.live,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩,live.work,live.endpoint⟩

end Discv5.SendMessage.ARM64
