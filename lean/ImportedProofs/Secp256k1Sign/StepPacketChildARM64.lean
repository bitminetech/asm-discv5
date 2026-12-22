import ImportedProofs.Secp256k1Sign.StepPacketHostARM64

namespace Discv5.OnDatagram.ARM64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : Arm64.State}
  {u : Service b i d initial} {tr : ChildTrace}

variable {l : LinkLayout} {s : Arm64.State}

def Service.stepLoan (W : BitVec 64 → Prop) : Service b i d initial → Prop
  | .message g =>
      ∀ a more x, OnMessagePacket.ARM64.Reached g.c g.input (a :: more) x →
        ∀ q, W q → OnMessagePacket.ARM64.CallerFree g.c a x q
  | .handshake g =>
      ∀ a more x, OnHandshake.ARM64.Prefix g.c g.input (a :: more) x →
        ∀ q, W q → OnHandshake.ARM64.CallerFree g.c a x q
  | .challenge g =>
      OnWhoareyou.ARM64.CallerAccess (W) g.params.link g.a.cpu g.a.input g.params.code ∧
      ∀ q, W q → g.params.plan.auth.caller q

theorem ChildReport.step_frame {W : BitVec 64 → Prop} (report : ChildReport u tr v)
    (loan : u.stepLoan W) (q : BitVec 64) (hq : W q) :
    v.mem.read8 q = initial.mem.read8 q := by
  cases report with
  | message _ call => exact call.keep fun a more x ha => loan a more x ha q hq
  | handshake _ call => exact call.keep fun a more x ha => loan a more x ha q hq
  | challenge g _ call =>
    refine Eq.trans ?_ (congrArg (fun x => x.mem.read8 q) g.start)
    exact (call.keep loan.1 loan.2).byte q hq

end Discv5.OnDatagram.ARM64
