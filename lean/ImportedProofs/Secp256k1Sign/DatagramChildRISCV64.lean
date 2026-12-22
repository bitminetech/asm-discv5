import ImportedProofs.Secp256k1Sign.DatagramServicesRISCV64

namespace Discv5

open SendMessage (Layout Word)
open RequestDispatch (Chain)

set_option maxHeartbeats 3400000
set_option maxRecDepth 48000

variable {l : Layout} {code : Word → Prop} {d d' : SendMessage.Input}
  {b b' : HandleMessage.Directory} {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage}
  {initial other : LogDistance.RISCV64.Machine}

namespace OnMessagePacket.RISCV64

variable {c : Driver p linked l code d b initial} {c' : Driver p linked l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : LogDistance.RISCV64.Machine}

theorem Entry.check_datagram (h : Entry c i) (path : Execution c i es v) : DatagramCall c i es v := by
  have proof := _root_.RISCV64.discv5_on_message_packet.equal
  obtain ⟨_,bound⟩ := proof.termination p linked l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨h,path,proof.reference p linked l code d b initial c i h es v path,
    proof.abi p linked l code d b initial c i h es v path,
    proof.memorySafety.2 p linked l code d b initial c i h es v path,
    (proof.concurrency p linked l code d b initial c i h es v path).1,
    proof.effects p linked l code d b initial c i h es v path,count,ops,budget⟩

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

variable {c : Driver p linked l code d b initial} {c' : Driver p linked l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : LogDistance.RISCV64.Machine}

theorem Entry.check_datagram (h : Entry c i) (path : Execution c i es v) : DatagramCall c i es v := by
  have proof := _root_.RISCV64.discv5_on_handshake.equal
  obtain ⟨_,bound⟩ := proof.termination p linked l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨h,path,proof.reference p linked l code d b initial c i h es v path,
    proof.abi p linked l code d b initial c i h es v path,
    proof.memorySafety.2 p linked l code d b initial c i h es v path,
    (proof.concurrency p linked l code d b initial c i h es v path).1,
    proof.effects p linked l code d b initial c i h es v path,count,ops,budget⟩

end OnHandshake.RISCV64

end Discv5

namespace Discv5.OnDatagram.RISCV64

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

inductive Service (b : Buffers) (i : Input) (d : Delivery) (p : Bucket.RISCV64.Placement) (initial : LogDistance.RISCV64.Machine) where
  | message (g : OnMessagePacket.RISCV64.DatagramHost b i d p initial)
  | handshake (g : OnHandshake.RISCV64.DatagramHost b i d p initial)
  | challenge (g : OnWhoareyou.RISCV64.DatagramHost b d p initial)

inductive ChildTrace where
  | message (es : List OnMessagePacket.RISCV64.Event)
  | handshake (es : List OnHandshake.RISCV64.Event)
  | challenge (z : OnWhoareyou.RISCV64.Journey)

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

def LastRun (g : OnWhoareyou.RISCV64.DatagramHost b d p initial) (z : OnWhoareyou.RISCV64.Journey) (v : LogDistance.RISCV64.Machine) :=
  let site := z.returnSite g.a.runtime g.params.plan g.a.input
  g.a.runtime.localRun site.tick site.machine site.cpu .exit v ∧
    OnWhoareyou.RISCV64.Running g.a.runtime v (z.out g.a.runtime g.params.plan g.a.input)

inductive ChildRun : Service b i d p initial → ChildTrace → LogDistance.RISCV64.Machine → Prop where
  | message (g : OnMessagePacket.RISCV64.DatagramHost b i d p initial) {es y}
      (call : OnMessagePacket.RISCV64.Execution g.c g.input es y) :
      ChildRun (.message g) (.message es) y
  | handshake (g : OnHandshake.RISCV64.DatagramHost b i d p initial) {es y}
      (call : OnHandshake.RISCV64.Execution g.c g.input es y) :
      ChildRun (.handshake g) (.handshake es) y
  | challenge (g : OnWhoareyou.RISCV64.DatagramHost b d p initial) {z y}
      (call : OnWhoareyou.RISCV64.Ran g.a z) (last : LastRun g z y) :
      ChildRun (.challenge g) (.challenge z) y

inductive ChildReport : Service b i d p initial → ChildTrace → LogDistance.RISCV64.Machine → Prop where
  | message (g : OnMessagePacket.RISCV64.DatagramHost b i d p initial) {es y}
      (call : OnMessagePacket.RISCV64.DatagramCall g.c g.input es y) :
      ChildReport (.message g) (.message es) y
  | handshake (g : OnHandshake.RISCV64.DatagramHost b i d p initial) {es y}
      (call : OnHandshake.RISCV64.DatagramCall g.c g.input es y) :
      ChildReport (.handshake g) (.handshake es) y
  | challenge (g : OnWhoareyou.RISCV64.DatagramHost b d p initial) {z y}
      (data : ChallengeInput d g.a.input)
      (call : OnWhoareyou.RISCV64.DatagramCall g.a z) (last : LastRun g z y) :
      ChildReport (.challenge g) (.challenge z) y

theorem ChildRun.report (run : ChildRun u tr v) (data : Delivered b i d (PacketEncode.RISCV64.ramView p initial)) :
    ChildReport u tr v := by
  cases run with
  | message g path => exact .message g ((g.entry data).check_datagram path)
  | handshake g path => exact .handshake g ((g.entry data).check_datagram path)
  | challenge g path last => exact .challenge g (g.input data) (OnWhoareyou.RISCV64.Ran.datagram path) last

theorem Service.run (g : Service b i d p initial) (data : Delivered b i d (PacketEncode.RISCV64.ramView p initial)) :
    ∃ tr v, ChildRun g tr v := by
  cases g with
  | message g =>
    obtain ⟨_,_,call⟩ := (g.entry data).datagram
    exact ⟨_,_,.message g call.run⟩
  | handshake g =>
    obtain ⟨_,_,call⟩ := (g.entry data).datagram
    exact ⟨_,_,.handshake g call.run⟩
  | challenge g =>
    obtain ⟨z,path,_⟩ := _root_.RISCV64.discv5_on_whoareyou.equal.reference g.params g.a
    obtain ⟨v,run,done⟩ := (g.a.resources.finished path).ran
    exact ⟨_,v,.challenge g path ⟨run,done⟩⟩

def ChildTrace.handler : ChildTrace → Handler
  | .message _ => .message
  | .handshake _ => .handshake
  | .challenge _ => .whoareyou

theorem ChildRun.destination (run : ChildRun u tr v) : d.destination = tr.handler := by
  cases run with
  | message g _ | handshake g _ | challenge g => exact g.destination

end Discv5.OnDatagram.RISCV64
