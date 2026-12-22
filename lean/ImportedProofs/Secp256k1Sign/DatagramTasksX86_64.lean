import ImportedProofs.Secp256k1Sign.DatagramBorrowX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

/-- The concrete child call, independent of the evidence used to prepare its inputs. -/
inductive Task where
  | message {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : X86.Cpu}
      (c : OnMessagePacket.X86_64.Driver auth l code out dir initial) (a : OnMessagePacket.Input)
  | handshake {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : X86.Cpu}
      (c : OnHandshake.X86_64.Driver auth l code out dir initial) (a : OnHandshake.Input)
  | challenge {params : OnWhoareyou.X86_64.Parameters} (a : OnWhoareyou.X86_64.Invocation params)

noncomputable def Service.task : Service b i d initial → Task
  | .message g => .message g.c g.input
  | .handshake g => .handshake g.c g.input
  | .challenge g => .challenge g.a

def Task.ready : Task → Prop
  | .message c a => OnMessagePacket.X86_64.Entry c a
  | .handshake c a => OnHandshake.X86_64.Entry c a
  | .challenge _ => True

theorem Service.ready (g : Service b i d initial) (data : Delivered b i d (Crypto.X86_64.byteView initial.mem)) :
    g.task.ready := by
  cases g with
  | message a | handshake a => exact a.entry data
  | challenge => trivial

inductive TaskRun : Task → ChildTrace → X86.Cpu → Prop where
  | message {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : X86.Cpu}
      (c : OnMessagePacket.X86_64.Driver auth l code out dir initial) (a : OnMessagePacket.Input) {es y}
      (call : OnMessagePacket.X86_64.Execution c a es y) : TaskRun (.message c a) (.message es) y
  | handshake {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : X86.Cpu}
      (c : OnHandshake.X86_64.Driver auth l code out dir initial) (a : OnHandshake.Input) {es y}
      (call : OnHandshake.X86_64.Execution c a es y) : TaskRun (.handshake c a) (.handshake es) y
  | challenge {params : OnWhoareyou.X86_64.Parameters} (a : OnWhoareyou.X86_64.Invocation params) {z}
      (call : OnWhoareyou.X86_64.Ran a z) :
      TaskRun (.challenge a) (.challenge z) (z.out params.link a.input)

theorem Service.replay (path : TaskRun u.task tr v) : ChildRun u tr v := by
  cases u with
  | message g => cases path with
    | message _ _ call => exact .message g call
  | handshake g => cases path with
    | handshake _ _ call => exact .handshake g call
  | challenge g => cases path with
    | challenge _ call => exact .challenge g call

inductive PublicTasks : Task → Task → Prop where
  | message {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : X86.Cpu}
      {c : OnMessagePacket.X86_64.Driver auth l code out dir initial} {c' : OnMessagePacket.X86_64.Driver auth l code out' dir' other}
      {a a' : OnMessagePacket.Input} (same : OnMessagePacket.X86_64.Comparable c c' a a') :
      PublicTasks (.message c a) (.message c' a')
  | handshake {auth : MsgFinish.X86_64.Authority} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : X86.Cpu}
      {c : OnHandshake.X86_64.Driver auth l code out dir initial} {c' : OnHandshake.X86_64.Driver auth l code out' dir' other}
      {a a' : OnHandshake.Input} (same : OnHandshake.X86_64.Comparable c c' a a') :
      PublicTasks (.handshake c a) (.handshake c' a')
  | challenge {params : OnWhoareyou.X86_64.Parameters} {a a' : OnWhoareyou.X86_64.Invocation params}
      (same : OnWhoareyou.X86_64.SamePublic a a') : PublicTasks (.challenge a) (.challenge a')

end Discv5.OnDatagram.X86_64
