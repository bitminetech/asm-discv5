import ImportedProofs.Secp256k1Sign.DatagramThroughRISCV64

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
structure Comparable (q : Ticket r p g place b i) (w : Ticket r' p g place b j) : Prop where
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
      PublicTasks h.task h'.task

inductive Coupled (a : Through q) (c : Through w) :
    Option ChildTrace → Option ChildTrace → RegisterMachine → RegisterMachine → CPU → CPU → Prop where
  | drop {k k' out out'}
      (left : Discarded r i a.tick a.f a.cpu k out)
      (right : Discarded r' j c.tick c.f c.cpu k' out') :
      Coupled a c none none out out' (exitState (decideRoute a.cpu)) (exitState (decideRoute c.cpu))
  | handle {d₁ d₂ : Delivery} {k x k' x' out out' es fs y z}
      (left : Arrived r place b i d₁ a.tick a.f a.cpu k x)
      (right : Arrived r' place b j d₂ c.tick c.f c.cpu k' x')
      (h : Service b i d₁ place x)
      (h' : Service b j d₂ place x')
      (one : Station r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h)
      (two : Station r' (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h')
      (run : CompletedService r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h (r.resumeTick a.tick a.cpu) es y out)
      (run' : CompletedService r' (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h' (r'.resumeTick c.tick c.cpu) fs z out')
      (pair : ChildPair h.task h'.task es fs y z)
      (same : d₁.destination = d₂.destination)
      (tail : tailEvents r.link d₁.destination (h.exitCPU layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) y es) =
        tailEvents r'.link d₂.destination (h'.exitCPU layout (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) z fs)) :
      Coupled a c (some es) (some fs) out out'
        (finishAt layout (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h es y)
        (finishAt layout (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h' fs z)

variable {a : Through q} {c : Through w}

theorem Coupled.runs {es fs out out' y z}
    (pair : Coupled a c es fs out out' y z) :
    Completion r place b i a.tick a.f a.cpu es out y ∧
    Completion r' place b j c.tick c.f c.cpu fs out' z := by
  cases pair with
  | drop left right => exact ⟨.drop left,.drop right⟩
  | handle left right h h' one two run run' _ _ _ =>
    exact ⟨.handle left h one run,.handle right h' two run'⟩

theorem Comparable.couple (pub : Comparable q w) (a : Through q) (c : Through w) :
    ∃ es fs out out' y z, Coupled a c es fs out out' y z := by
  have flags := pub.packet.public.flag
  cases left : reference i with
  | none =>
    have right : reference j = none := by
      cases eq : reference j with
      | none => rfl
      | some d₂ => rw [left,eq] at flags; contradiction
    obtain ⟨_,_,h⟩ := a.front.rights.discard a.front.front a.decode left
    obtain ⟨_,_,h'⟩ := c.front.rights.discard c.front.front c.decode right
    exact ⟨_,_,_,_,_,_,.drop h h'⟩
  | some d₁ =>
    cases right : reference j with
    | none => rw [left,right] at flags; contradiction
    | some d₂ =>
      obtain ⟨k,x,lhs⟩ := a.front.rights.arrive a.front.front a.decode left
      obtain ⟨k',x',rhs⟩ := c.front.rights.arrive c.front.front c.decode right
      obtain ⟨h,h',grant,grant',same⟩ := pub.handlers a c d₁ d₂ k x k' x' lhs rhs
      have one : Station r (dispatchTo r.link r.initial.pc d₁.destination (decideRoute a.cpu)) h := ⟨lhs.site,lhs.frame,grant⟩
      have two : Station r' (dispatchTo r'.link r'.initial.pc d₂.destination (decideRoute c.cpu)) h' := ⟨rhs.site,rhs.frame,grant'⟩
      have top : frameSP r.initial = frameSP r'.initial := by unfold frameSP; rw [pub.sp]
      obtain ⟨_,_,_,_,_,_,run,run',pair,eq,tail⟩ := one.pair two same pub.pc top pub.link
        (r.resumeTick a.tick a.cpu) (r'.resumeTick c.tick c.cpu)
      exact ⟨_,_,_,_,_,_,.handle lhs rhs h h' one two run run' pair eq tail⟩

end Discv5.OnDatagram.RISCV64
