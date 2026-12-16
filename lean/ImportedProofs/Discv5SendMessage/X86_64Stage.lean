import ImportedProofs.Discv5SendMessage.X86_64Invoke
import ImportedProofs.Discv5SendMessage.FindScope

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

def FindArgs (s : Cpu) (l : Layout) :=
  s.regs.rdi = l.scratch.base ∧ s.regs.rsi = l.target.base ∧ s.regs.rdx = l.endpoint.base

def SendArgs (s : Cpu) (l : Layout) :=
  s.regs.rdi = l.scratch.base ∧ s.regs.rsi = l.endpoint.base

theorem stage_find {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .find) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendFind initial.rip s
    Replay initial.rip (continuation initial) s (findTrace initial.rip s.regs.rsp) t ∧
    FieldCall s t l .find initial.rip 25 code ∧ FindArgs t l := by
  have path := send_find entry cur valid
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 25) live.sp
  refine ⟨path,⟨rfl,ret,cur.live,rfl,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩,live.work,live.peer,live.endpoint⟩

theorem stage_send {initial : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 76 s)
    (v : l.Valid i) (a : l.isa = .x86_64)
    (valid : canonical (childPC initial.rip .send) = true)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSend initial.rip s
    Replay initial.rip (continuation initial) s (sendTrace initial.rip s.regs.rsp) t ∧
    FieldCall s t l .send initial.rip 79 code ∧ SendArgs t l := by
  have path := send_send entry cur valid
  obtain ⟨sp,ret,step⟩ := push_frame (s := s) (code := code) v a (sitePC initial.rip 79) live.sp
  refine ⟨path,⟨rfl,ret,cur.live,rfl,live.work,live.peer,live.endpoint,live.state,
    live.head,sp,rfl,rfl,step⟩,live.work,live.endpoint⟩

end Discv5.SendMessage.X86_64
