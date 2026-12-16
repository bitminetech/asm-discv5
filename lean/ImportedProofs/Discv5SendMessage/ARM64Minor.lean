import ImportedProofs.Discv5SendMessage.ARM64Transfer

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

structure FieldCall (s t : State) (l : Layout) (kind : Child) (base : Address)
    (next : Site) (code : Address → Prop) : Prop where
  pc : t.pc = childPC base kind
  link : continuation t = sitePC base next
  running : t.status = .Running
  work : t.readReg64 (.gpr 28) = l.scratch.base
  peer : t.readReg64 (.gpr 19) = l.target.base
  endpoint : t.readReg64 (.gpr 20) = l.endpoint.base
  state : t.readReg64 (.gpr 23) = l.state
  head : t.readReg64 (.gpr 22) = l.header.base
  sp : t.sp = l.childSP
  slot : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  probe : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  memory : Changes (SendMessage.scope l code).protected s.mem t.mem l.frame.stack.Contains

def FieldArgs (s : State) (dst src : Address) (len : Nat) :=
  s.readReg64 .x0 = dst ∧ s.readReg64 .x1 = src ∧ s.readReg64 .x2 = BitVec.ofNat 64 len

theorem stage_source {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSource initial.pc s
    Replay initial.pc (continuation initial) s (sourceTrace initial.pc) t ∧
    FieldCall s t l .copy initial.pc 23 code ∧ FieldArgs t l.outgoingId.base l.sourceId.base 32 := by
  have path := send_source entry cur
  have dst : s.readReg64 (.gpr 22)+40#64 = l.outgoingId.base := by
    rw [live.head]
    exact id_address l
  refine ⟨path,⟨rfl,rfl,cur.live,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩,dst,?_,rfl⟩
  exact congrArg (fun q => q+72) live.state

theorem stage_count {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s)
    (live : Live s l) {value : Address} (count : s.readReg64 (.gpr 9) = value) (code : Address → Prop) :
    let t := sendCount initial.pc s
    Replay initial.pc (continuation initial) s (countTrace initial.pc) t ∧
    FieldCall s t l .storeBE initial.pc 39 code ∧ FieldArgs t l.nonce.base value 4 := by
  have path := send_count entry cur
  have dst : s.readReg64 (.gpr 22)+16#64 = l.nonce.base := by
    rw [live.head]
    exact nonce_address l
  refine ⟨path,⟨rfl,rfl,cur.live,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩,dst,?_,rfl⟩
  exact count

end Discv5.SendMessage.ARM64
