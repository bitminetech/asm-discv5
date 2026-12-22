import ImportedProofs.Secp256k1Sign.DatagramWhoCallRISCV64
import ImportedProofs.Secp256k1Sign.DatagramReturnFrameRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open OnDatagram.RISCV64 (ParentByte ParentFrame CallFrame Tail frameSP returnedCPU)

set_option maxHeartbeats 3800000
set_option maxRecDepth 50000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}
  {r : OnDatagram.RISCV64.Runtime layout ordinary} {s : CPU}
  {p : Parameters} {a : Invocation p} {z : Journey}

/-- The child can write its own RAM and schedule peers there. Its physical
    write region excludes the caller's executable and saved stack bytes. -/
structure CallerLoan (r : OnDatagram.RISCV64.Runtime layout ordinary) (p : Parameters) : Prop where
  ram : ∀ q, p.ordinary q → ordinary q
  apart : ∀ q, ParentByte r q → layout.observed q → ¬p.ordinary (layout.backing q)

theorem DatagramCall.frame (h : DatagramCall a z)
    (f : ParentFrame r a.runtime.entered s) (rights : CallerLoan r p) :
    let t := z.out a.runtime p.plan a.input
    ∃ n, Running a.runtime n t ∧ CallFrame r a.runtime.entered n s t := by
  obtain ⟨n,done,effects⟩ := a.resources.effects h.run
  have start := a.resources.opening.start.mapped.regs
  have same (j : BitVec 5) : a.runtime.initial.reg j = s.reg j :=
    Option.some.inj ((start.gprs j).symm.trans (f.here.mapped.regs.gprs j))
  exact ⟨n,done,done.mapped.regs,done.system,done.ram.widen rights.ram,effects,
    done.gp.trans (same 3),done.tp.trans (same 4),
    fun q hit seen => done.ram.outside _ (rights.apart q hit seen)⟩

theorem DatagramCall.tail {buf : OnDatagram.Buffers} {packet : OnDatagram.Input}
    {msg : OnDatagram.Delivery} {place : Bucket.RISCV64.Placement} (h : DatagramCall a z)
    (site : OnDatagram.RISCV64.Entered r.link r.initial.pc (frameSP r.initial) buf packet msg place a.runtime.entered)
    (f : ParentFrame r a.runtime.entered s) (rights : CallerLoan r p)
    (access : ∀ n, Running a.runtime n (z.out a.runtime p.plan a.input) →
      OnDatagram.RISCV64.SafeOperands (OnDatagram.RISCV64.rejoin msg.destination
        (returnedCPU layout s (z.out a.runtime p.plan a.input) n)) .exit) :
    let t := z.out a.runtime p.plan a.input
    ∃ n, Running a.runtime n t ∧ Tail r msg.destination n (returnedCPU layout s t n) := by
  obtain ⟨n,done,call⟩ := h.frame f rights
  have view := a.resources.opening.start.mapped.regs
  have link := view.gprs 1
  have stack := view.gprs 2
  change (a.runtime.entered.regs.get? .x1).map id = _ at link
  change (a.runtime.entered.regs.get? .x2).map id = _ at stack
  rw [Option.map_id] at link stack
  refine ⟨n,done,f.tail call (h.returned.continuation.trans ?_) (h.returned.stack.trans ?_)
    (access n done)⟩
  · exact Option.some.inj (link.symm.trans site.back)
  · exact Option.some.inj (stack.symm.trans site.stack)

end Discv5.OnWhoareyou.RISCV64
