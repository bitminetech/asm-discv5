import ImportedProofs.Secp256k1Sign.DatagramChildARM64

namespace Discv5.OnDatagram.ARM64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {initial v : Arm64.State}
  {u : Service b i d initial} {tr : ChildTrace}

variable {l : LinkLayout} {s : Arm64.State}

def Service.borrow (l : LinkLayout) (s : Arm64.State) : Service b i d initial → Prop
  | .message g =>
      ∀ a more x, OnMessagePacket.ARM64.Reached g.c g.input (a :: more) x →
        ∀ q, ParentByte l s q → OnMessagePacket.ARM64.CallerFree g.c a x q
  | .handshake g =>
      ∀ a more x, OnHandshake.ARM64.Prefix g.c g.input (a :: more) x →
        ∀ q, ParentByte l s q → OnHandshake.ARM64.CallerFree g.c a x q
  | .challenge g =>
      OnWhoareyou.ARM64.CallerAccess (ParentByte l s) g.params.link g.a.cpu g.a.input g.params.code ∧
      ∀ q, ParentByte l s q → g.params.plan.auth.caller q

theorem ChildReport.tail (report : ChildReport u tr v)
    (site : Entered l s.pc (s.sp-96) b i d initial)
    (frame : ParentFrame l s initial) (loan : u.borrow l s)
    (access : ExitAccess l s v) :
    Tail l s d.destination v := by
  cases report with
  | message _ call => exact call.tail site frame loan access
  | handshake _ call => exact call.tail site frame loan access
  | challenge g _ call =>
    rw [← g.start] at site frame
    exact call.tail site frame loan.1 loan.2 access

end Discv5.OnDatagram.ARM64
