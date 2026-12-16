import ImportedProofs.Discv5SendMessage.X86_64Permit
import Proofs.Discv5SendMessageX86_64FirstCalls
import Proofs.Discv5SendMessageX86_64NonceCalls
import Proofs.Discv5SendMessageX86_64LastCalls

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.Random.X86_64

structure DrawCall (s t : Cpu) (l : Layout) (d : DrawSite) (base : Address)
    (next : Site) (code : Address → Prop) : Prop where
  pc : t.rip = childPC base .random
  link : continuation t = sitePC base next
  running : t.ms = none
  forward : t.flags.df = s.flags.df
  arg : t.regs.get .rdi = l.state
  dest : output t = d.region l
  work : t.regs.r15 = l.scratch.base
  peer : t.regs.rbx = l.target.base
  endpoint : t.regs.rbp = l.endpoint.base
  state : t.regs.r14 = l.state
  head : t.regs.r13 = l.header.base
  sp : t.regs.rsp = l.childSP
  slot : t.regs.r12 = s.regs.r12
  probe : t.regs.r12 = s.regs.r12
  memory : Changes (SendMessage.scope l code).protected (byteView s.mem) (byteView t.mem) l.frame.stack.Contains

theorem prepare_iv {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .random) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendIv initial.rip s
    Replay initial.rip (continuation initial) s (ivTrace initial.rip s.regs.rsp) t ∧
    DrawCall s t l .iv initial.rip 17 code := by
  have path := send_iv entry cur valid
  have addr : s.regs.r13+0 = (DrawSite.iv.region l).base := by
    rw [live.head]
    exact BitVec.add_zero _
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 17) live.sp
  refine ⟨path,rfl,ret,cur.live,rfl,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩
  exact congrArg (fun q => (⟨q,16⟩ : Crypto.Baseline.Region)) addr

theorem prepare_nonce {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .random) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendNonce initial.rip s
    Replay initial.rip (continuation initial) s (nonceTrace initial.rip s.regs.rsp) t ∧
    DrawCall s t l .nonce initial.rip 50 code := by
  have path := send_nonce entry cur valid
  have addr : s.regs.r13+16 = (DrawSite.nonce.region l).base := by
    rw [live.head]
    change l.scratch.base+1200#64+16#64 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 50) live.sp
  refine ⟨path,rfl,ret,cur.live,rfl,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩
  exact congrArg (fun q => (⟨q,12⟩ : Crypto.Baseline.Region)) addr

theorem prepare_suffix {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .random) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSuffix initial.rip s
    Replay initial.rip (continuation initial) s (suffixTrace initial.rip s.regs.rsp) t ∧
    DrawCall s t l .suffix initial.rip 41 code := by
  have path := send_suffix entry cur valid
  have addr : s.regs.r13+20 = (DrawSite.suffix.region l).base := by
    rw [live.head]
    change l.scratch.base+1200#64+20#64 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 41) live.sp
  refine ⟨path,rfl,ret,cur.live,rfl,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩
  exact congrArg (fun q => (⟨q,8⟩ : Crypto.Baseline.Region)) addr

theorem prepare_key {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .random) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendKey initial.rip s
    Replay initial.rip (continuation initial) s (keyTrace initial.rip s.regs.rsp) t ∧
    DrawCall s t l .key initial.rip 54 code := by
  have path := send_key entry cur valid
  have addr : s.regs.r15+13064 = (DrawSite.key.region l).base := by
    rw [live.work]
    rfl
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 54) live.sp
  refine ⟨path,rfl,ret,cur.live,rfl,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩
  exact congrArg (fun q => (⟨q,16⟩ : Crypto.Baseline.Region)) addr

theorem prepare_probe {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 58 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .random) = true)
    (live : Live s l) (buf : s.regs.r12 = l.probeData.base) (code : Address → Prop) :
    let t := sendProbe initial.rip s
    Replay initial.rip (continuation initial) s (probeTrace initial.rip s.regs.rsp) t ∧
    DrawCall s t l .message initial.rip 62 code := by
  have path := send_probe entry cur valid
  have addr : s.regs.r12+24 = (DrawSite.message.region l).base := by
    rw [buf]
    change l.scratch.base+13096#64+24#64 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 62) live.sp
  refine ⟨path,rfl,ret,cur.live,rfl,live.state,?_,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩
  exact congrArg (fun q => (⟨q,4⟩ : Crypto.Baseline.Region)) addr

end Discv5.SendMessage.X86_64
