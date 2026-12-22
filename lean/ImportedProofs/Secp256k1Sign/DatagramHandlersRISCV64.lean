import ImportedProofs.Secp256k1Sign.DatagramEntriesRISCV64
import Equal.Discv5OnMessagePacketRISCV64
import Equal.Discv5OnHandshakeRISCV64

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

structure DatagramCall (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (v : LogDistance.RISCV64.Machine) : Prop where
  entry : Entry c i
  run : Execution c i es v
  result : Result c i v
  returned : OnPing.RISCV64.Returned initial v
  safe : Protected c i es v
  audited : Chain (Audit c i) ((route linked l initial).parts i) initial es v
  settled : Settlement c i es v
  count : es.length ≤ 17
  localCount : (es.flatMap Event.localOps).length ≤ 72
  budget : Budget c i (es.map (Event.steps c i)).sum

theorem Entry.datagram (h : Entry c i) : ∃ es v, DatagramCall c i es v := by
  have proof := _root_.RISCV64.discv5_on_message_packet.equal
  obtain ⟨⟨es,v,path⟩,bound⟩ := proof.termination p linked l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨es,v,h,path,proof.reference p linked l code d b initial c i h es v path,
    proof.abi p linked l code d b initial c i h es v path,
    proof.memorySafety.2 p linked l code d b initial c i h es v path,
    (proof.concurrency p linked l code d b initial c i h es v path).1,
    proof.effects p linked l code d b initial c i h es v path,count,ops,budget⟩

theorem DatagramCall.public (a : DatagramCall c i es v) (f : DatagramCall c' j fs w)
    (same : Comparable c c' i j) :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((route linked l initial).parts i) (initial,other) (es.zip fs) (v,w) ∧
    Disclosure c c' i j es fs v w ∧
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((route linked l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n := by
  have proof := _root_.RISCV64.discv5_on_message_packet.equal
  obtain ⟨count,ops,paired⟩ := proof.publicTrace p linked l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run
  exact ⟨count,ops,paired,proof.disclosure p linked l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run,
    proof.timing p linked l code d d' b b' initial other c c' i j a.entry f.entry same es fs v w a.run f.run⟩

end OnMessagePacket.RISCV64

namespace OnHandshake.RISCV64

variable {c : Driver p linked l code d b initial} {c' : Driver p linked l code d' b' other}
  {i j : Input} {es fs : List Event} {v w : LogDistance.RISCV64.Machine}

structure DatagramCall (c : Driver p linked l code d b initial) (i : Input)
    (es : List Event) (v : LogDistance.RISCV64.Machine) : Prop where
  entry : Entry c i
  run : Execution c i es v
  result : Result c i v
  returned : OnPing.RISCV64.Returned initial v
  safe : Protected c i es v
  audited : Chain (Audit c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial es v
  settled : Settlement c i es v
  count : es.length ≤ 37
  localCount : (es.flatMap Event.localOps).length ≤ 132
  budget : Budget c i (es.map (Event.steps c i)).sum

theorem Entry.datagram (h : Entry c i) : ∃ es v, DatagramCall c i es v := by
  have proof := _root_.RISCV64.discv5_on_handshake.equal
  obtain ⟨⟨es,v,path⟩,bound⟩ := proof.termination p linked l code d b initial c i h
  obtain ⟨count,ops,budget⟩ := bound es v path
  exact ⟨es,v,h,path,proof.reference p linked l code d b initial c i h es v path,
    proof.abi p linked l code d b initial c i h es v path,
    proof.memorySafety.2 p linked l code d b initial c i h es v path,
    (proof.concurrency p linked l code d b initial c i h es v path).1,
    proof.effects p linked l code d b initial c i h es v path,count,ops,budget⟩

theorem DatagramCall.public (a : DatagramCall c i es v) (f : DatagramCall c' j fs w)
    (same : Comparable c c' i j) :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) (initial,other) (es.zip fs) (v,w) ∧
    Disclosure c c' i j es fs v w ∧
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n := by
  have proof := _root_.RISCV64.discv5_on_handshake.equal
  obtain ⟨count,ops,paired⟩ := proof.publicTrace p linked l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run
  exact ⟨count,ops,paired,proof.disclosure p linked l code d d' b b' initial other c c' i j
    a.entry f.entry same es fs v w a.run f.run,
    proof.timing p linked l code d d' b b' initial other c c' i j a.entry f.entry same es fs v w a.run f.run⟩

end OnHandshake.RISCV64

end Discv5
