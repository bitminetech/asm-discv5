import ImportedProofs.Secp256k1Sign.DatagramEntriesX86_64
import Equal.Discv5OnMessagePacketX86_64
import Equal.Discv5OnHandshakeX86_64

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

structure DatagramCall (c : Driver auth l code d b initial) (i : Input)
    (es : List Event) (v : X86.Cpu) : Prop where
  entry : Entry c i
  run : Execution c i es v
  result : Result c i v
  returned : OnPing.X86_64.Returned initial v
  safe : Protected c i es v
  audited : Chain (Audit c i) ((route l initial).parts i) initial es v
  settled : Settlement c i es v
  count : es.length ≤ 17
  localCount : (es.flatMap Event.localOps).length ≤ 57
  budget : Budget c i (es.map Event.steps).sum

theorem Entry.datagram (h : Entry c i) : ∃ es v, DatagramCall c i es v := by
  have proof := _root_.X86_64.discv5_on_message_packet.equal
  obtain ⟨⟨es,v,path⟩,bound⟩ := proof.termination auth l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨es,v,h,path,proof.reference auth l code d b initial c i h es v path,
    proof.abi auth l code d b initial c i h es v path,
    proof.memorySafety.2 auth l code d b initial c i h es v path,
    (proof.concurrency auth l code d b initial c i h es v path).1,
    proof.effects auth l code d b initial c i h es v path,count,ops,budget⟩

theorem DatagramCall.public (a : DatagramCall c i es v) (f : DatagramCall c' j fs w)
    (same : Comparable c c' i j) :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((route l initial).parts i) (initial,other) (es.zip fs) (v,w) ∧
    Disclosure c c' i j es fs v w ∧
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((route l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n := by
  have proof := _root_.X86_64.discv5_on_message_packet.equal
  obtain ⟨count,ops,paired⟩ := proof.publicTrace auth l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run
  exact ⟨count,ops,paired,proof.disclosure auth l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run,
    proof.timing auth l code d d' b b' initial other c c' i j a.entry f.entry same es fs v w a.run f.run⟩

end OnMessagePacket.X86_64

namespace OnHandshake.X86_64

variable {c : Driver auth l code d b initial} {c' : Driver auth l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : X86.Cpu}

structure DatagramCall (c : Driver auth l code d b initial) (i : Input)
    (es : List Event) (v : X86.Cpu) : Prop where
  entry : Entry c i
  run : Execution c i es v
  result : Result c i v
  returned : OnPing.X86_64.Returned initial v
  safe : Protected c i es v
  audited : Chain (Audit c i) ((plan l initial).parts i) initial es v
  settled : Settlement c i es v
  count : es.length ≤ 37
  localCount : (es.flatMap Event.localOps).length ≤ 92
  budget : Budget c i (es.map Event.steps).sum

theorem Entry.datagram (h : Entry c i) : ∃ es v, DatagramCall c i es v := by
  have proof := _root_.X86_64.discv5_on_handshake.equal
  obtain ⟨⟨es,v,path⟩,bound⟩ := proof.termination auth l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨es,v,h,path,proof.reference auth l code d b initial c i h es v path,
    proof.abi auth l code d b initial c i h es v path,
    proof.memorySafety.2 auth l code d b initial c i h es v path,
    (proof.concurrency auth l code d b initial c i h es v path).1,
    proof.effects auth l code d b initial c i h es v path,count,ops,budget⟩

theorem DatagramCall.public (a : DatagramCall c i es v) (f : DatagramCall c' j fs w)
    (same : Comparable c c' i j) :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((plan l initial).parts i) (initial,other) (es.zip fs) (v,w) ∧
    Disclosure c c' i j es fs v w ∧
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((plan l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n := by
  have proof := _root_.X86_64.discv5_on_handshake.equal
  obtain ⟨count,ops,paired⟩ := proof.publicTrace auth l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run
  exact ⟨count,ops,paired,proof.disclosure auth l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run,
    proof.timing auth l code d d' b b' initial other c c' i j a.entry f.entry same es fs v w a.run f.run⟩

end OnHandshake.X86_64

end Discv5
