import ImportedProofs.Secp256k1Sign.DatagramFrontTraceRISCV64
import ImportedProofs.Secp256k1Sign.DatagramTicketRISCV64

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

section
variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i j : Input} {s t : CPU}
  {g : Decoder} {layout : TranslatedMemory} {m n : RegisterMachine}

theorem Continuation.together {base' sp' : Word} {l' : LinkLayout} {a : Landing g l base sp b i s m}
    {c : Landing g l' base' sp' b j t n}
    {plan other} (h : Continuation layout a plan) (k : Continuation layout c other)
    (same : SamePacket i j) (link : l = l') (ip : base = base') (stack : sp = sp') :
    ∃ u v x y ops more events, Routed layout a plan ops events x u ∧
      Routed layout c other more events y v ∧ ops.length = more.length ∧ ops.length ≤ budget ∧
      routeEvents l (returnedCPU layout s u x) = routeEvents l' (returnedCPU layout t v y) := by
  subst l' base' sp'
  exact h.same_packet k same

end

structure Through (q : Ticket r p g place b i) where
  m : RegisterMachine
  n : RegisterMachine
  o : RegisterMachine
  z : RegisterMachine
  v : RegisterMachine
  t : CPU
  u : CPU
  xs : List Copy.RISCV64.Access
  ys : List Copy.RISCV64.Access
  front : Arrival q m n o z v t u xs ys
  ops : List instruction
  events : List PacketDecode.RISCV64.Observation
  f : RegisterMachine
  w : CPU
  decode : Routed layout front.landing q.plan ops events f w

variable {j : Input} {r' : Runtime layout ordinary}
  {q : Ticket r p g place b i} {w : Ticket r' p g place b j}


noncomputable def Through.cpu (a : Through q) :=
  returnedCPU layout (toDecoder r.link r.initial.pc a.u) a.w a.f

def Through.tick (a : Through q) := r.statusTick a.t a.xs a.ys a.ops

structure Aligned (a : Through q) (c : Through w) : Prop where
  endpoint : a.xs = c.xs
  packet : a.ys = c.ys
  bounded : a.xs.length = 226 ∧ a.ys.length = 7 * i.packet.size + 2
  front : frontEvents r.link r.initial a.t a.u = frontEvents r'.link r'.initial c.t c.u
  decode : a.events = c.events
  length : a.ops.length = c.ops.length
  limit : a.ops.length ≤ budget
  route : routeEvents r.link a.cpu = routeEvents r'.link c.cpu
  last : lastEvents r.link r.initial.pc i a.cpu = lastEvents r'.link r'.initial.pc j c.cpu

theorem Ticket.together (q : Ticket r p g place b i) (w : Ticket r' p g place b j)
    (same : SamePacket i j) (link : r.link = r'.link)
    (pc : r.initial.pc = r'.initial.pc) (sp : r.initial.reg 2 = r'.initial.reg 2) :
    ∃ a : Through q, ∃ c : Through w, Aligned a c := by
  have top : frameSP r.initial = frameSP r'.initial := by unfold frameSP; rw [sp]
  obtain ⟨m,left⟩ := q.open_run
  obtain ⟨m',right⟩ := w.open_run
  have first := right.start.first
  have eq : endpointSite r'.link r'.initial b = endpointSite r.link r.initial b := by
    unfold endpointSite
    rw [link,pc,top]
  rw [eq] at first
  obtain ⟨n,n',xs,h,k,len⟩ := left.start.first.pair first
  change Call (target r.link r.initial.pc .copyEndpoint) m' n' xs at k
  rw [link,pc] at k
  obtain ⟨o,t,one⟩ := q.stage left h
  obtain ⟨o',t',two⟩ := w.stage right k
  have next := two.prepared.next
  have eq' : payloadSite r'.link r'.initial b j = payloadSite r.link r.initial b i := by
    unfold payloadSite
    rw [link,pc,top,same.public.size]
  rw [eq'] at next
  obtain ⟨z,z',ys,h',k',count⟩ := one.prepared.next.pair next
  change Call (target r.link r.initial.pc .copyPacket) o' z' ys at k'
  rw [link,pc] at k'
  obtain ⟨v,u,front⟩ := q.front one h'
  obtain ⟨v',u',front'⟩ := w.front two k'
  have a := q.arrival front
  have c := w.arrival front'
  obtain ⟨y,y',f,f',ops,more,events,path,path',bound,limit,route⟩ :=
    a.rights.next.together c.rights.next same link pc top
  have fst := (front.copied.fields front.project).public
    (front'.copied.fields front'.project) r.link pc sp same.ipv4
  have last := last_public path.selected path'.selected same.public pc top r.link
  refine ⟨⟨m,n,o,z,v,t,u,xs,ys,a,ops,events,f,y,path⟩,
    ⟨m',n',o',z',v',t',u',xs,ys,c,more,events,f',y',path'⟩,
    rfl,rfl,⟨len,count⟩,?_,rfl,bound,limit,route,?_⟩
  · rw [← link]
    exact fst
  · rw [← link]
    exact last

end Discv5.OnDatagram.RISCV64
