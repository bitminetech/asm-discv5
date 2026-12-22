import ImportedProofs.Secp256k1Sign.DatagramChildX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : X86.Cpu}
  {u : Service b i d initial} {tr : ChildTrace}

variable {l : LinkLayout} {s : X86.Cpu} {A : Crypto.Baseline.Authority}

def Service.borrow (l : LinkLayout) (s : X86.Cpu) : Service b i d initial → Prop
  | .message g =>
      ∀ a more x, OnMessagePacket.X86_64.Reached g.c g.input (a :: more) x →
        ∀ q, ParentByte l s q → OnMessagePacket.X86_64.CallerFree g.input g.c a x q
  | .handshake g =>
      ∀ a more x, OnHandshake.X86_64.Prefix g.c g.input (a :: more) x →
        ∀ q, ParentByte l s q → OnHandshake.X86_64.CallerFree g.c a x q
  | .challenge g =>
      OnWhoareyou.X86_64.CallerAccess (ParentByte l s) g.params.link g.a.cpu g.a.input g.params.code ∧
      (∀ q, ParentByte l s q → g.a.owner.scope.protected q ∧ ¬g.a.owner.key.writable q) ∧
      ∀ q, ParentByte l s q → g.params.plan.auth.caller q

theorem ChildReport.tail (report : ChildReport u tr v)
    (site : Entered l s.rip (s.regs.rsp-56) b i d initial)
    (frame : ParentFrame A l s initial) (loan : u.borrow l s)
    (access : ExitAccess A l s d.destination v) :
    Tail A l s d.destination v := by
  cases report with
  | message _ call => exact call.tail site frame loan access
  | handshake _ call => exact call.tail site frame loan access
  | challenge g _ call =>
    rw [← g.start] at site frame
    exact call.tail site frame loan.1 loan.2.1 loan.2.2 access

end Discv5.OnDatagram.X86_64
