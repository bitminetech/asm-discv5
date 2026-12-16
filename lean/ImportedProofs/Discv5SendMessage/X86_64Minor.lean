import ImportedProofs.Discv5SendMessage.X86_64Transfer

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

structure FieldCall (s t : Cpu) (l : Layout) (kind : Child) (base : Address)
    (next : Site) (code : Address → Prop) : Prop where
  pc : t.rip = childPC base kind
  link : continuation t = sitePC base next
  running : t.ms = none
  forward : t.flags.df = s.flags.df
  work : t.regs.r15 = l.scratch.base
  peer : t.regs.rbx = l.target.base
  endpoint : t.regs.rbp = l.endpoint.base
  state : t.regs.r14 = l.state
  head : t.regs.r13 = l.header.base
  sp : t.regs.rsp = l.childSP
  slot : t.regs.r12 = s.regs.r12
  probe : t.regs.r12 = s.regs.r12
  memory : Changes (SendMessage.scope l code).protected (byteView s.mem) (byteView t.mem) l.frame.stack.Contains

def FieldArgs (s : Cpu) (dst src : Address) (len : Nat) :=
  s.regs.rdi = dst ∧ s.regs.rsi = src ∧ s.regs.rdx = BitVec.ofNat 64 len

theorem stage_source {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .copy) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSource initial.rip s
    Replay initial.rip (continuation initial) s (sourceTrace initial.rip s.regs.rsp) t ∧
    FieldCall s t l .copy initial.rip 21 code ∧ FieldArgs t l.outgoingId.base l.sourceId.base 32 := by
  have path := send_source entry cur valid
  have dst : s.regs.r13+40#64 = l.outgoingId.base := by
    rw [live.head]
    exact id_address l
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 21) live.sp
  refine ⟨path,⟨rfl,ret,cur.live,rfl,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩,dst,?_,rfl⟩
  exact congrArg (fun q => q+72) live.state

theorem stage_count {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .storeBE) = true)
    (live : Live s l) {value : Address} (count : s.regs.rsi = value) (code : Address → Prop) :
    let t := sendCount initial.rip s
    Replay initial.rip (continuation initial) s (countTrace initial.rip s.regs.rsp) t ∧
    FieldCall s t l .storeBE initial.rip 37 code ∧ FieldArgs t l.nonce.base value 4 := by
  have path := send_count entry cur valid
  have dst : s.regs.r13+16#64 = l.nonce.base := by
    rw [live.head]
    exact nonce_address l
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 37) live.sp
  refine ⟨path,⟨rfl,ret,cur.live,rfl,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩,dst,?_,rfl⟩
  exact count

end Discv5.SendMessage.X86_64
