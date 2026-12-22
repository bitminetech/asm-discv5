import ImportedProofs.Secp256k1Sign.StepPacketRunRISCV64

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

variable {j : Input} {r' : Runtime layout ordinary}
  {q : Ticket r p g place b i} {w : Ticket r' p g place b j}

/-- Public inputs and the child deployment obligations, restricted to
    handler calls reached by the two executions. -/
structure LoopPublic (q : Ticket r p g place b i) (w : Ticket r' p g place b j) (W V : BitVec 64 → Prop) : Prop where
  packet : SamePacket i j
  link : r.link = r'.link
  pc : r.initial.pc = r'.initial.pc
  sp : r.initial.reg 2 = r'.initial.reg 2
  handlers : ∀ (a : Through q) (c : Through w) (d₁ d₂ : Delivery) k x k' x',
    Arrived r place b i d₁ a.tick a.f a.cpu k x →
    Arrived r' place b j d₂ c.tick c.f c.cpu k' x' →
    ∃ (h : Service b i d₁ place x)
      (h' : Service b j d₂ place x'),
      ServiceAccess r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h ∧
      ServiceAccess r' (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h' ∧
      h.stepLoan layout W ∧ h'.stepLoan layout V ∧
      PublicTasks h.task h'.task

variable {W V : BitVec 64 → Prop}

theorem LoopPublic.couple (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) (a : Through q) (c : Through w) :
    ∃ es fs out out' y z, Coupled a c es fs out out' y z ∧
      (∀ p, W p → y.mem.read8 p = r.initial.mem.read8 p) ∧
      (∀ p, V p → z.mem.read8 p = r'.initial.mem.read8 p) := by
  have flags := pub.packet.public.flag
  cases left : reference i with
  | none =>
    have right : reference j = none := by
      cases eq : reference j with
      | none => rfl
      | some d₂ => rw [left,eq] at flags; contradiction
    obtain ⟨_,_,h⟩ := a.front.rights.discard a.front.front a.decode left
    obtain ⟨_,_,h'⟩ := c.front.rights.discard c.front.front c.decode right
    refine ⟨_,_,_,_,_,_,.drop h h',?_,?_⟩
    · rw [Through.cpu,h.memory]; exact h₁.decoded a
    · rw [Through.cpu,h'.memory]; exact h₂.decoded c
  | some d₁ =>
    cases right : reference j with
    | none => rw [left,right] at flags; contradiction
    | some d₂ =>
      obtain ⟨k,x,lhs⟩ := a.front.rights.arrive a.front.front a.decode left
      obtain ⟨k',x',rhs⟩ := c.front.rights.arrive c.front.front c.decode right
      obtain ⟨h,h',grant,grant',free,free',same⟩ := pub.handlers a c d₁ d₂ k x k' x' lhs rhs
      have one : Station r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station r' (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h' := ⟨rhs.site,rhs.frame,grant'⟩
      have top : frameSP r.initial = frameSP r'.initial := by unfold frameSP; rw [pub.sp]
      obtain ⟨_,_,_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc top pub.link
        (r.resumeTick a.tick a.cpu) (r'.resumeTick c.tick c.cpu)
      refine ⟨_,_,_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail,?_,?_⟩
      · intro p hp
        rw [run.memory,Through.cpu,run.report.step_frame lhs.frame free p hp]
        obtain ⟨_,_,_,_,_,mem⟩ := a.decode.selected.called left r.link
        rw [mem,reset_outside _ _ _ (h₁.reset p hp)]
        exact h₁.decoded a p hp
      · intro p hp
        rw [run'.memory,Through.cpu,run'.report.step_frame rhs.frame free' p hp]
        obtain ⟨_,_,_,_,_,mem⟩ := c.decode.selected.called right r'.link
        rw [mem,reset_outside _ _ _ (h₂.reset p hp)]
        exact h₂.decoded c p hp

theorem Ticket.loop_pair (q : Ticket r p g place b i) (w : Ticket r' p g place b j) (pub : LoopPublic q w W V)
    (h₁ : StepLoan q W) (h₂ : StepLoan w V) :
    ∃ a : Journey q, ∃ c : Journey w, Twin a c ∧
      (∀ p, W p → a.final.mem.read8 p = r.initial.mem.read8 p) ∧
      (∀ p, V p → c.final.mem.read8 p = r'.initial.mem.read8 p) := by
  obtain ⟨a,c,matched⟩ := q.together w pub.packet pub.link pub.pc pub.sp
  obtain ⟨es,fs,out,out',y,z,pair,one,two⟩ := pub.couple h₁ h₂ a c
  obtain ⟨left,right⟩ := pair.runs
  exact ⟨⟨a.m,a.n,a.o,a.z,a.v,a.t,a.u,a.xs,a.ys,a.front,a.ops,a.events,a.f,a.w,a.decode,es,out,y,left⟩,
    ⟨c.m,c.n,c.o,c.z,c.v,c.t,c.u,c.xs,c.ys,c.front,c.ops,c.events,c.f,c.w,c.decode,fs,out',z,right⟩,⟨matched,pair⟩,one,two⟩

end Discv5.OnDatagram.RISCV64
