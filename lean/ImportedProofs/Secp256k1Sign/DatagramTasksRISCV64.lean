import ImportedProofs.Secp256k1Sign.DatagramBorrowRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

/-- The concrete child call, independent of the evidence used to prepare its inputs. -/
inductive Task where
  | message {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : LogDistance.RISCV64.Machine}
      (c : OnMessagePacket.RISCV64.Driver p linked l code out dir initial) (a : OnMessagePacket.Input)
  | handshake {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : LogDistance.RISCV64.Machine}
      (c : OnHandshake.RISCV64.Driver p linked l code out dir initial) (a : OnHandshake.Input)
  | challenge {params : OnWhoareyou.RISCV64.Parameters} (a : OnWhoareyou.RISCV64.Invocation params)

noncomputable def Service.task : Service b i d p initial → Task
  | .message g => .message g.c g.input
  | .handshake g => .handshake g.c g.input
  | .challenge g => .challenge g.a

def Task.ready : Task → Prop
  | .message c a => OnMessagePacket.RISCV64.Entry c a
  | .handshake c a => OnHandshake.RISCV64.Entry c a
  | .challenge _ => True

theorem Service.ready (g : Service b i d p initial) (data : Delivered b i d (PacketEncode.RISCV64.ramView p initial)) :
    g.task.ready := by
  cases g with
  | message a | handshake a => exact a.entry data
  | challenge => trivial

inductive TaskRun : Task → ChildTrace → LogDistance.RISCV64.Machine → Prop where
  | message {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : LogDistance.RISCV64.Machine}
      (c : OnMessagePacket.RISCV64.Driver p linked l code out dir initial) (a : OnMessagePacket.Input) {es y}
      (call : OnMessagePacket.RISCV64.Execution c a es y) : TaskRun (.message c a) (.message es) y
  | handshake {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out : SendMessage.Input} {dir : HandleMessage.Directory} {initial : LogDistance.RISCV64.Machine}
      (c : OnHandshake.RISCV64.Driver p linked l code out dir initial) (a : OnHandshake.Input) {es y}
      (call : OnHandshake.RISCV64.Execution c a es y) : TaskRun (.handshake c a) (.handshake es) y
  | challenge {params : OnWhoareyou.RISCV64.Parameters} (a : OnWhoareyou.RISCV64.Invocation params) {z y}
      (call : OnWhoareyou.RISCV64.Ran a z)
      (last : let site := z.returnSite a.runtime params.plan a.input
        a.runtime.localRun site.tick site.machine site.cpu .exit y ∧
          OnWhoareyou.RISCV64.Running a.runtime y (z.out a.runtime params.plan a.input)) :
      TaskRun (.challenge a) (.challenge z) y

theorem Service.replay (path : TaskRun u.task tr v) : ChildRun u tr v := by
  cases u with
  | message g => cases path with
    | message _ _ call => exact .message g call
  | handshake g => cases path with
    | handshake _ _ call => exact .handshake g call
  | challenge g => cases path with
    | challenge _ call last => exact .challenge g call last

inductive PublicTasks : Task → Task → Prop where
  | message {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : LogDistance.RISCV64.Machine}
      {c : OnMessagePacket.RISCV64.Driver p linked l code out dir initial} {c' : OnMessagePacket.RISCV64.Driver p linked l code out' dir' other}
      {a a' : OnMessagePacket.Input} (same : OnMessagePacket.RISCV64.Comparable c c' a a') :
      PublicTasks (.message c a) (.message c' a')
  | handshake {p : Bucket.RISCV64.Placement} {linked : Hash.RISCV64.LinkedImage} {l : SendMessage.Layout} {code : SendMessage.Word → Prop}
      {out out' : SendMessage.Input} {dir dir' : HandleMessage.Directory} {initial other : LogDistance.RISCV64.Machine}
      {c : OnHandshake.RISCV64.Driver p linked l code out dir initial} {c' : OnHandshake.RISCV64.Driver p linked l code out' dir' other}
      {a a' : OnHandshake.Input} (same : OnHandshake.RISCV64.Comparable c c' a a') :
      PublicTasks (.handshake c a) (.handshake c' a')
  | challenge {params : OnWhoareyou.RISCV64.Parameters} {a a' : OnWhoareyou.RISCV64.Invocation params}
      (same : OnWhoareyou.RISCV64.SamePublic a a') : PublicTasks (.challenge a) (.challenge a')

end Discv5.OnDatagram.RISCV64
