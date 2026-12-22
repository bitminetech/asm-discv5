import ImportedProofs.Secp256k1Sign.DatagramExecutionRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget)
open Discv5.Reseed.RISCV64 (projectedMemory)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {g : Decoder} {plan : Timeline g.layout g.ordinary} {ops : List instruction}
  {events : List PacketDecode.RISCV64.Observation} {v f : RegisterMachine} {u w : CPU}
  {a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v}


variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

variable {q : Ticket r p g place b i} {a : Through q}
  {tr : Option ChildTrace} {out : RegisterMachine} {final : CPU} {rest : List Access}

/-- On success the selected service receives the decoded header, packet,
    canonical sender and empty message buffer. The caller's epilogue leaves
    the callee's memory intact. -/
def Agrees (a : Through q) (tr : Option ChildTrace) (final : CPU) : Prop :=
  Stored b i (toDecoder r.link r.initial.pc a.u).mem ∧
  (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
  (reference i = none → tr = none ∧ final.mem = a.cpu.mem) ∧
  ∀ d₁, reference i = some d₁ →
    ∃ x es y, ∃ h : Service b i d₁ place x,
      tr = some es ∧ Entered r.link r.initial.pc (frameSP r.initial) b i d₁ place x ∧
      ChildRun h es y ∧ ChildReport h es y ∧ final.mem = (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) y es).mem

theorem Logged.agrees (log : Logged a tr out final rest) : Agrees a tr final := by
  refine ⟨a.front.landing.stored,log.completion.result.1,?_,?_⟩
  · intro bad
    cases log with
    | drop path => exact ⟨rfl,path.memory⟩
    | handle arr _ _ _ => rw [arr.selected] at bad; contradiction
  · intro d₁ yes
    cases log with
    | drop path => rw [path.bad] at yes; contradiction
    | handle arr h _ done =>
      rw [arr.selected] at yes
      cases Option.some.inj yes
      exact ⟨_,_,_,h,rfl,arr.site,done.run,done.report,done.memory⟩

theorem Logged.returns (log : Logged a tr out final rest) :
    WrapperReturnABI r.initial final ∧ VirtualState layout out final :=
  ⟨log.completion.result.2.2.1,log.completion.result.2.2.2.1⟩

theorem Logged.inside (log : Logged a tr out final rest) :
    contained layout (a.localEvents ++ rest) := by
  rw [contained_append]
  refine ⟨a.inside log.completion,?_⟩
  cases log with
  | drop _ => simp [contained]
  | handle _ _ _ done =>
    obtain ⟨_,path,ret⟩ := done.native
    exact Runtime.exit_inside path ret

theorem Journey.log (j : Journey q) :
    ∃ rest, Logged j.through j.child j.out j.final rest := by
  have typed : ∀ {es out y}, Completion r place b i j.through.tick j.through.f j.through.cpu es out y →
      ∃ rest, Logged j.through es out y rest := by
    intro es out y h
    cases h with
    | drop path => exact ⟨_,.drop path⟩
    | handle arr h station done => exact ⟨_,.handle arr h station done⟩
  exact typed j.done

end Discv5.OnDatagram.RISCV64
