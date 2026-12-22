import ImportedProofs.Secp256k1Sign.StepPacketHostX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

variable {l : LinkLayout} {s : X86.Cpu} {A : Crypto.Baseline.Authority}

def Service.stepLoan (W : BitVec 64 → Prop) : Service b i d initial → Prop
  | .message g =>
      ∀ a more x, OnMessagePacket.X86_64.Reached g.c g.input (a :: more) x →
        ∀ q, W q → OnMessagePacket.X86_64.CallerFree g.input g.c a x q
  | .handshake g =>
      ∀ a more x, OnHandshake.X86_64.Prefix g.c g.input (a :: more) x →
        ∀ q, W q → OnHandshake.X86_64.CallerFree g.c a x q
  | .challenge g =>
      OnWhoareyou.X86_64.CallerAccess (W) g.params.link g.a.cpu g.a.input g.params.code ∧
      (∀ q, W q → g.a.owner.scope.protected q ∧ ¬g.a.owner.key.writable q) ∧
      ∀ q, W q → g.params.plan.auth.caller q

theorem ChildReport.step_frame {W : BitVec 64 → Prop} (report : ChildReport u tr v)
    (loan : u.stepLoan W) (q : BitVec 64) (hq : W q) :
    v.mem.read q = initial.mem.read q := by
  cases report with
  | message _ call => exact call.keep fun a more x ha => loan a more x ha q hq
  | handshake _ call => exact call.keep fun a more x ha => loan a more x ha q hq
  | challenge g _ call =>
    refine Eq.trans ?_ (congrArg (fun x => x.mem.read q) g.start)
    exact (call.keep loan.1 loan.2.1 loan.2.2) q hq

end Discv5.OnDatagram.X86_64
