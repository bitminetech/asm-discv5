import ImportedProofs.Secp256k1Sign.DatagramChildRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform)
open Discv5.RecordChange.RISCV64 (projection)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary} {s : CPU}

def CallerMapping (r : Runtime layout ordinary) (p : Bucket.RISCV64.Placement) :=
  ∀ q, ParentByte r q → layout.observed q → layout.backing q = p.physical q

def Service.borrow (r : Runtime layout ordinary) : Service b i d p initial → Prop
  | .message g => CallerMapping r p ∧ ∀ q, ParentByte r q → layout.observed q →
      ∀ a more x, OnMessagePacket.RISCV64.Reached g.c g.input (a :: more) x →
        OnMessagePacket.RISCV64.CallerFree g.c g.input a x q
  | .handshake g => CallerMapping r p ∧ ∀ q, ParentByte r q → layout.observed q →
      ∀ a more x, OnHandshake.RISCV64.Prefix g.c g.input (a :: more) x →
        OnHandshake.RISCV64.CallerFree g.c a x q
  | .challenge g => OnWhoareyou.RISCV64.CallerLoan r g.params

noncomputable def Service.exitCPU (layout : TranslatedMemory) (s : CPU) (v : RegisterMachine) :
    Service b i d p initial → ChildTrace → CPU
  | .challenge g, .challenge z =>
      returnedCPU layout s (z.out g.a.runtime g.params.plan g.a.input) v
  | _, _ => projection layout v s

def Service.host (r : Runtime layout ordinary) (v : RegisterMachine) :
    Service b i d p initial → Prop
  | .challenge _ => True
  | _ => ReturnHost r v

/-- Local replay remains on the same link, translation, peer schedule
    and initial CPU, with the platform rooted at its certified boundary. -/
def Resumed (r : Runtime layout ordinary) (h : Handler) (v : RegisterMachine) (cpu : CPU) :=
  ∃ m, ∃ platform : PeerPlatform layout ordinary m r.initial,
    Tail {r with entered := m, platform := platform} h v cpu

theorem ChildReport.tail (report : ChildReport u tr v)
    (site : Entered r.link r.initial.pc (frameSP r.initial) b i d p initial)
    (frame : ParentFrame r initial s) (loan : u.borrow r) (host : u.host r v)
    (access : SafeOperands (rejoin d.destination (u.exitCPU layout s v tr)) .exit) :
    Resumed r d.destination v (u.exitCPU layout s v tr) := by
  cases report with
  | message g call =>
    change ReturnHost r v at host
    exact ⟨v,host.platform,call.tail site frame host loan.1 loan.2 access⟩
  | handshake g call =>
    change ReturnHost r v at host
    exact ⟨v,host.platform,call.tail site frame host loan.1 loan.2 access⟩
  | @challenge g z y _ call last =>
    rw [← g.start] at site frame
    have done := last.2
    have view := g.a.resources.opening.start.mapped.regs
    have same (j : BitVec 5) : g.a.runtime.initial.reg j = s.reg j :=
      Option.some.inj ((view.gprs j).symm.trans (frame.here.mapped.regs.gprs j))
    have link := view.gprs 1
    have stack := view.gprs 2
    change (g.a.runtime.entered.regs.get? .x1).map id = _ at link
    change (g.a.runtime.entered.regs.get? .x2).map id = _ at stack
    rw [Option.map_id] at link stack
    have bound : CallFrame r g.a.runtime.entered v s (z.out g.a.runtime g.params.plan g.a.input) :=
      ⟨done.mapped.regs,done.system,done.ram.widen loan.ram,done.effects,
        done.gp.trans (same 3),done.tp.trans (same 4),
        fun q hit seen => done.ram.outside _ (loan.apart q hit seen)⟩
    exact ⟨r.entered,r.platform,frame.tail bound
      (call.returned.continuation.trans (Option.some.inj (link.symm.trans site.back)))
      (call.returned.stack.trans (Option.some.inj (stack.symm.trans site.stack))) access⟩

end Discv5.OnDatagram.RISCV64
