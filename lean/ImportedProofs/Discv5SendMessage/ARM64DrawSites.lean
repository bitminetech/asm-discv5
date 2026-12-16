import ImportedProofs.Discv5SendMessage.ARM64Permit
import Proofs.Discv5SendMessageARM64FirstCalls
import Proofs.Discv5SendMessageARM64NonceCalls
import Proofs.Discv5SendMessageARM64LastCalls

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.Random.ARM64

structure DrawCall (s t : State) (l : Layout) (d : DrawSite) (base : Address)
    (next : Site) (code : Address → Prop) : Prop where
  pc : t.pc = childPC base .random
  link : continuation t = sitePC base next
  running : t.status = .Running
  arg : t.readReg64 .x0 = l.state
  dest : callerOutputRegion t = d.region l
  work : t.readReg64 (.gpr 28) = l.scratch.base
  peer : t.readReg64 (.gpr 19) = l.target.base
  endpoint : t.readReg64 (.gpr 20) = l.endpoint.base
  state : t.readReg64 (.gpr 23) = l.state
  head : t.readReg64 (.gpr 22) = l.header.base
  sp : t.sp = l.childSP
  slot : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  probe : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  memory : Changes (SendMessage.scope l code).protected s.mem t.mem l.frame.stack.Contains

theorem prepare_iv {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendIv initial.pc s
    Replay initial.pc (continuation initial) s (ivTrace initial.pc) t ∧
    DrawCall s t l .iv initial.pc 19 code := by
  have path := send_iv entry cur
  have addr : s.readReg64 (.gpr 22)+0 = (DrawSite.iv.region l).base := by
    rw [live.head]
    exact BitVec.add_zero _
  refine ⟨path,rfl,rfl,cur.live,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩
  exact congrArg (fun q => (⟨q,16⟩ : Crypto.Baseline.Region)) addr

theorem prepare_nonce {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendNonce initial.pc s
    Replay initial.pc (continuation initial) s (nonceTrace initial.pc) t ∧
    DrawCall s t l .nonce initial.pc 51 code := by
  have path := send_nonce entry cur
  have addr : s.readReg64 (.gpr 22)+16 = (DrawSite.nonce.region l).base := by
    rw [live.head]
    change l.scratch.base+1200#64+16#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨path,rfl,rfl,cur.live,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩
  exact congrArg (fun q => (⟨q,12⟩ : Crypto.Baseline.Region)) addr

theorem prepare_suffix {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSuffix initial.pc s
    Replay initial.pc (continuation initial) s (suffixTrace initial.pc) t ∧
    DrawCall s t l .suffix initial.pc 43 code := by
  have path := send_suffix entry cur
  have addr : s.readReg64 (.gpr 22)+20 = (DrawSite.suffix.region l).base := by
    rw [live.head]
    change l.scratch.base+1200#64+20#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨path,rfl,rfl,cur.live,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩
  exact congrArg (fun q => (⟨q,8⟩ : Crypto.Baseline.Region)) addr

theorem prepare_key {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s)
    (live : Live s l) (code : Address → Prop) :
    let t := sendKey initial.pc s
    Replay initial.pc (continuation initial) s (keyTrace initial.pc) t ∧
    DrawCall s t l .key initial.pc 56 code := by
  have path := send_key entry cur
  have addr : s.readReg64 (.gpr 28)+13064 = (DrawSite.key.region l).base := by
    rw [live.work]
    rfl
  refine ⟨path,rfl,rfl,cur.live,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩
  exact congrArg (fun q => (⟨q,16⟩ : Crypto.Baseline.Region)) addr

theorem prepare_probe {initial : State} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s)
    (live : Live s l) (buf : s.readReg64 (.gpr 24) = l.probeData.base) (code : Address → Prop) :
    let t := sendProbe initial.pc s
    Replay initial.pc (continuation initial) s (probeTrace initial.pc) t ∧
    DrawCall s t l .message initial.pc 68 code := by
  have path := send_probe entry cur
  have addr : s.readReg64 (.gpr 24)+24 = (DrawSite.message.region l).base := by
    rw [buf]
    change l.scratch.base+13096#64+24#64 = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨path,rfl,rfl,cur.live,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,live.sp,rfl,rfl,.refl _ _ _⟩
  exact congrArg (fun q => (⟨q,4⟩ : Crypto.Baseline.Region)) addr

end Discv5.SendMessage.ARM64
