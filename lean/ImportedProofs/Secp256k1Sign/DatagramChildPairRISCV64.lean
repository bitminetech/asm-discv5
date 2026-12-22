import ImportedProofs.Secp256k1Sign.DatagramTasksRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

open RequestDispatch (Chain)

/-- Joint evidence for the actual handler traces, disclosures and costs. -/
inductive ChildPair : Task → Task → ChildTrace → ChildTrace → LogDistance.RISCV64.Machine → LogDistance.RISCV64.Machine → Prop where
  | message {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : LogDistance.RISCV64.Machine}
      {c : OnMessagePacket.RISCV64.Driver p linked l code out dir initial} {c' : OnMessagePacket.RISCV64.Driver p linked l code out' dir' other}
      {a a' : OnMessagePacket.Input} {es fs : List OnMessagePacket.RISCV64.Event} {v w : LogDistance.RISCV64.Machine}
      (paired : es.length = fs.length ∧
        es.flatMap OnMessagePacket.RISCV64.Event.localOps = fs.flatMap OnMessagePacket.RISCV64.Event.localOps ∧
        Chain (OnMessagePacket.RISCV64.Coupled c c' a a') ((OnMessagePacket.RISCV64.route linked l initial).parts a)
          (initial,other) (es.zip fs) (v,w) ∧
        OnMessagePacket.RISCV64.Disclosure c c' a a' es fs v w ∧
        ∀ cost : OnMessagePacket.RISCV64.Costs, ∃ n, OnMessagePacket.RISCV64.Charges cost c c' a a'
          ((OnMessagePacket.RISCV64.route linked l initial).parts a) (initial,other) (es.zip fs) (v,w) n n) :
      ChildPair (.message c a) (.message c' a') (.message es) (.message fs) v w
  | handshake {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : LogDistance.RISCV64.Machine}
      {c : OnHandshake.RISCV64.Driver p linked l code out dir initial} {c' : OnHandshake.RISCV64.Driver p linked l code out' dir' other}
      {a a' : OnHandshake.Input} {es fs : List OnHandshake.RISCV64.Event} {v w : LogDistance.RISCV64.Machine}
      (paired : es.length = fs.length ∧
        es.flatMap OnHandshake.RISCV64.Event.localOps = fs.flatMap OnHandshake.RISCV64.Event.localOps ∧
        Chain (OnHandshake.RISCV64.Coupled c c' a a') ((OnHandshake.RISCV64.plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts a)
          (initial,other) (es.zip fs) (v,w) ∧
        OnHandshake.RISCV64.Disclosure c c' a a' es fs v w ∧
        ∀ cost : OnHandshake.RISCV64.Costs, ∃ n, OnHandshake.RISCV64.Charges cost c c' a a'
          ((OnHandshake.RISCV64.plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts a) (initial,other) (es.zip fs) (v,w) n n) :
      ChildPair (.handshake c a) (.handshake c' a') (.handshake es) (.handshake fs) v w
  | challenge {params : OnWhoareyou.RISCV64.Parameters} {a a' : OnWhoareyou.RISCV64.Invocation params}
      {z z' : OnWhoareyou.RISCV64.Journey} {v w : LogDistance.RISCV64.Machine}
      (eq : OnWhoareyou.RISCV64.trace a z = OnWhoareyou.RISCV64.trace a' z')
      (release : OnWhoareyou.RISCV64.Released a a' z z') :
      ChildPair (.challenge a) (.challenge a') (.challenge z) (.challenge z') v w

theorem PublicTasks.run {first second : Task} (same : PublicTasks first second)
    (left : first.ready) (right : second.ready) :
    ∃ es fs y z, TaskRun first es y ∧ TaskRun second fs z ∧ ChildPair first second es fs y z := by
  cases same with
  | message same =>
    obtain ⟨_,_,one⟩ := OnMessagePacket.RISCV64.Entry.datagram left
    obtain ⟨_,_,two⟩ := OnMessagePacket.RISCV64.Entry.datagram right
    exact ⟨_,_,_,_,.message _ _ one.run,.message _ _ two.run,.message (one.public two same)⟩
  | handshake same =>
    obtain ⟨_,_,one⟩ := OnHandshake.RISCV64.Entry.datagram left
    obtain ⟨_,_,two⟩ := OnHandshake.RISCV64.Entry.datagram right
    exact ⟨_,_,_,_,.handshake _ _ one.run,.handshake _ _ two.run,.handshake (one.public two same)⟩
  | @challenge params a a' same =>
    obtain ⟨_,_,one,two,eq,release,_⟩ := same.datagram
    obtain ⟨_,runA,endA⟩ := (a.resources.finished one.run).ran
    obtain ⟨_,runB,endB⟩ := (a'.resources.finished two.run).ran
    exact ⟨_,_,_,_,.challenge a one.run ⟨runA,endA⟩,.challenge a' two.run ⟨runB,endB⟩,
      .challenge eq release⟩

theorem ChildPair.handler {first second : Task} {es fs : ChildTrace} {y z : LogDistance.RISCV64.Machine}
    (h : ChildPair first second es fs y z) : es.handler = fs.handler := by
  cases h <;> rfl

theorem Service.pair {other : LogDistance.RISCV64.Machine} {j : Input} {e : Delivery}
    {f : Service b j e p other} (same : PublicTasks u.task f.task)
    (left : Delivered b i d (PacketEncode.RISCV64.ramView p initial))
    (right : Delivered b j e (PacketEncode.RISCV64.ramView p other)) :
    ∃ es fs y z, ChildRun u es y ∧ ChildRun f fs z ∧
      ChildPair u.task f.task es fs y z ∧ d.destination = e.destination := by
  obtain ⟨es,fs,y,z,first,second,paired⟩ := same.run (u.ready left) (f.ready right)
  have a := Service.replay first
  have c := Service.replay second
  refine ⟨es,fs,y,z,a,c,paired,?_⟩
  exact a.destination.trans (paired.handler.trans c.destination.symm)

end Discv5.OnDatagram.RISCV64
