import ImportedProofs.Secp256k1Sign.DatagramTasksX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

open RequestDispatch (Chain)

/-- Joint evidence for the actual handler traces, disclosures and costs. -/
inductive ChildPair : Task → Task → ChildTrace → ChildTrace → X86.Cpu → X86.Cpu → Prop where
  | message {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : X86.Cpu}
      {c : OnMessagePacket.X86_64.Driver auth l code out dir initial} {c' : OnMessagePacket.X86_64.Driver auth l code out' dir' other}
      {a a' : OnMessagePacket.Input} {es fs : List OnMessagePacket.X86_64.Event} {v w : X86.Cpu}
      (paired : es.length = fs.length ∧
        es.flatMap OnMessagePacket.X86_64.Event.localOps = fs.flatMap OnMessagePacket.X86_64.Event.localOps ∧
        Chain (OnMessagePacket.X86_64.Coupled c c' a a') ((OnMessagePacket.X86_64.route l initial).parts a)
          (initial,other) (es.zip fs) (v,w) ∧
        OnMessagePacket.X86_64.Disclosure c c' a a' es fs v w ∧
        ∀ cost : OnMessagePacket.X86_64.Costs, ∃ n, OnMessagePacket.X86_64.Charges cost c c' a a'
          ((OnMessagePacket.X86_64.route l initial).parts a) (initial,other) (es.zip fs) (v,w) n n) :
      ChildPair (.message c a) (.message c' a') (.message es) (.message fs) v w
  | handshake {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : X86.Cpu}
      {c : OnHandshake.X86_64.Driver auth l code out dir initial} {c' : OnHandshake.X86_64.Driver auth l code out' dir' other}
      {a a' : OnHandshake.Input} {es fs : List OnHandshake.X86_64.Event} {v w : X86.Cpu}
      (paired : es.length = fs.length ∧
        es.flatMap OnHandshake.X86_64.Event.localOps = fs.flatMap OnHandshake.X86_64.Event.localOps ∧
        Chain (OnHandshake.X86_64.Coupled c c' a a') ((OnHandshake.X86_64.plan l initial).parts a)
          (initial,other) (es.zip fs) (v,w) ∧
        OnHandshake.X86_64.Disclosure c c' a a' es fs v w ∧
        ∀ cost : OnHandshake.X86_64.Costs, ∃ n, OnHandshake.X86_64.Charges cost c c' a a'
          ((OnHandshake.X86_64.plan l initial).parts a) (initial,other) (es.zip fs) (v,w) n n) :
      ChildPair (.handshake c a) (.handshake c' a') (.handshake es) (.handshake fs) v w
  | challenge {params : OnWhoareyou.X86_64.Parameters} {a a' : OnWhoareyou.X86_64.Invocation params}
      {z z' : OnWhoareyou.X86_64.Journey} {v w : X86.Cpu}
      (eq : OnWhoareyou.X86_64.trace a z = OnWhoareyou.X86_64.trace a' z')
      (release : OnWhoareyou.X86_64.Released a a' z z') :
      ChildPair (.challenge a) (.challenge a') (.challenge z) (.challenge z') v w

theorem PublicTasks.run {first second : Task} (same : PublicTasks first second)
    (left : first.ready) (right : second.ready) :
    ∃ es fs y z, TaskRun first es y ∧ TaskRun second fs z ∧ ChildPair first second es fs y z := by
  cases same with
  | message same =>
    obtain ⟨_,_,one⟩ := OnMessagePacket.X86_64.Entry.datagram left
    obtain ⟨_,_,two⟩ := OnMessagePacket.X86_64.Entry.datagram right
    exact ⟨_,_,_,_,.message _ _ one.run,.message _ _ two.run,.message (one.public two same)⟩
  | handshake same =>
    obtain ⟨_,_,one⟩ := OnHandshake.X86_64.Entry.datagram left
    obtain ⟨_,_,two⟩ := OnHandshake.X86_64.Entry.datagram right
    exact ⟨_,_,_,_,.handshake _ _ one.run,.handshake _ _ two.run,.handshake (one.public two same)⟩
  | @challenge params a a' same =>
    obtain ⟨_,_,one,two,eq,release,_⟩ := same.datagram
    exact ⟨_,_,_,_,.challenge a one.run,.challenge a' two.run,.challenge eq release⟩

theorem ChildPair.handler {first second : Task} {es fs : ChildTrace} {y z : X86.Cpu}
    (h : ChildPair first second es fs y z) : es.handler = fs.handler := by
  cases h <;> rfl

theorem Service.pair {other : X86.Cpu} {j : Input} {e : Delivery}
    {f : Service b j e other} (same : PublicTasks u.task f.task)
    (left : Delivered b i d (Crypto.X86_64.byteView initial.mem))
    (right : Delivered b j e (Crypto.X86_64.byteView other.mem)) :
    ∃ es fs y z, ChildRun u es y ∧ ChildRun f fs z ∧
      ChildPair u.task f.task es fs y z ∧ d.destination = e.destination := by
  obtain ⟨es,fs,y,z,first,second,paired⟩ := same.run (u.ready left) (f.ready right)
  have a := Service.replay first
  have c := Service.replay second
  refine ⟨es,fs,y,z,a,c,paired,?_⟩
  exact a.destination.trans (paired.handler.trans c.destination.symm)

end Discv5.OnDatagram.X86_64
