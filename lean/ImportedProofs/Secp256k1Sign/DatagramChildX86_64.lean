import ImportedProofs.Secp256k1Sign.DatagramServicesX86_64

namespace Discv5

open SendMessage (Layout Word)
open RequestDispatch (Chain)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {l : Layout} {code : Word → Prop} {d d' : SendMessage.Input}
  {b b' : HandleMessage.Directory} {auth : MsgFinish.X86_64.Authority} {initial other : X86.Cpu}

namespace OnMessagePacket.X86_64

variable {c : Driver auth l code d b initial} {c' : Driver auth l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : X86.Cpu}

theorem Entry.check_datagram (h : Entry c i) (path : Execution c i es v) : DatagramCall c i es v := by
  have proof := _root_.X86_64.discv5_on_message_packet.equal
  obtain ⟨_,bound⟩ := proof.termination auth l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨h,path,proof.reference auth l code d b initial c i h es v path,
    proof.abi auth l code d b initial c i h es v path,
    proof.memorySafety.2 auth l code d b initial c i h es v path,
    (proof.concurrency auth l code d b initial c i h es v path).1,
    proof.effects auth l code d b initial c i h es v path,count,ops,budget⟩

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

variable {c : Driver auth l code d b initial} {c' : Driver auth l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : X86.Cpu}

theorem Entry.check_datagram (h : Entry c i) (path : Execution c i es v) : DatagramCall c i es v := by
  have proof := _root_.X86_64.discv5_on_handshake.equal
  obtain ⟨_,bound⟩ := proof.termination auth l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨h,path,proof.reference auth l code d b initial c i h es v path,
    proof.abi auth l code d b initial c i h es v path,
    proof.memorySafety.2 auth l code d b initial c i h es v path,
    (proof.concurrency auth l code d b initial c i h es v path).1,
    proof.effects auth l code d b initial c i h es v path,count,ops,budget⟩

end OnHandshake.X86_64

end Discv5

namespace Discv5.OnDatagram.X86_64

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

inductive Service (b : Buffers) (i : Input) (d : Delivery) (initial : X86.Cpu) where
  | message (g : OnMessagePacket.X86_64.DatagramHost b i d initial)
  | handshake (g : OnHandshake.X86_64.DatagramHost b i d initial)
  | challenge (g : OnWhoareyou.X86_64.DatagramHost b d initial)

inductive ChildTrace where
  | message (es : List OnMessagePacket.X86_64.Event)
  | handshake (es : List OnHandshake.X86_64.Event)
  | challenge (z : OnWhoareyou.X86_64.Journey)

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

inductive ChildRun : Service b i d initial → ChildTrace → X86.Cpu → Prop where
  | message (g : OnMessagePacket.X86_64.DatagramHost b i d initial) {es y}
      (call : OnMessagePacket.X86_64.Execution g.c g.input es y) :
      ChildRun (.message g) (.message es) y
  | handshake (g : OnHandshake.X86_64.DatagramHost b i d initial) {es y}
      (call : OnHandshake.X86_64.Execution g.c g.input es y) :
      ChildRun (.handshake g) (.handshake es) y
  | challenge (g : OnWhoareyou.X86_64.DatagramHost b d initial) {z}
      (call : OnWhoareyou.X86_64.Ran g.a z) :
      ChildRun (.challenge g) (.challenge z) (z.out g.params.link g.a.input)

inductive ChildReport : Service b i d initial → ChildTrace → X86.Cpu → Prop where
  | message (g : OnMessagePacket.X86_64.DatagramHost b i d initial) {es y}
      (call : OnMessagePacket.X86_64.DatagramCall g.c g.input es y) :
      ChildReport (.message g) (.message es) y
  | handshake (g : OnHandshake.X86_64.DatagramHost b i d initial) {es y}
      (call : OnHandshake.X86_64.DatagramCall g.c g.input es y) :
      ChildReport (.handshake g) (.handshake es) y
  | challenge (g : OnWhoareyou.X86_64.DatagramHost b d initial) {z}
      (data : ChallengeInput d g.a.input)
      (call : OnWhoareyou.X86_64.DatagramCall g.a z) :
      ChildReport (.challenge g) (.challenge z) (z.out g.params.link g.a.input)

theorem ChildRun.report (run : ChildRun u tr v) (data : Delivered b i d (Crypto.X86_64.byteView initial.mem)) :
    ChildReport u tr v := by
  cases run with
  | message g path => exact .message g ((g.entry data).check_datagram path)
  | handshake g path => exact .handshake g ((g.entry data).check_datagram path)
  | challenge g path => exact .challenge g (g.input data) (OnWhoareyou.X86_64.Ran.datagram path)

theorem Service.run (g : Service b i d initial) (data : Delivered b i d (Crypto.X86_64.byteView initial.mem)) :
    ∃ tr v, ChildRun g tr v := by
  cases g with
  | message g =>
    obtain ⟨_,_,call⟩ := (g.entry data).datagram
    exact ⟨_,_,.message g call.run⟩
  | handshake g =>
    obtain ⟨_,_,call⟩ := (g.entry data).datagram
    exact ⟨_,_,.handshake g call.run⟩
  | challenge g =>
    obtain ⟨z,path,_⟩ := _root_.X86_64.discv5_on_whoareyou.equal.reference g.params g.a
    exact ⟨_,_,.challenge g path⟩

def ChildTrace.handler : ChildTrace → Handler
  | .message _ => .message
  | .handshake _ => .handshake
  | .challenge _ => .whoareyou

theorem ChildRun.destination (run : ChildRun u tr v) : d.destination = tr.handler := by
  cases run with
  | message g _ | handshake g _ | challenge g => exact g.destination

end Discv5.OnDatagram.X86_64
