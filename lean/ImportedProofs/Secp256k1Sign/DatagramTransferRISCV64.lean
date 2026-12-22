import ImportedProofs.Secp256k1Sign.DatagramMoveRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64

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

def endpointSite (l : LinkLayout) (s : CPU) (b : Buffers) :=
  b.fromSite (target l s.pc .copyEndpoint) (s.pc+48) (frameSP s)

def payloadSite (l : LinkLayout) (s : CPU) (b : Buffers) (i : Input) :=
  b.dataSite (target l s.pc .copyPacket) (s.pc+112) (frameSP s) i.packet.size

structure Start (layout : TranslatedMemory) (l : LinkLayout) (b : Buffers) (i : Input)
    (p : Placement) (s : CPU) (m : RegisterMachine) : Prop where
  valid : i.Valid
  space : CopySpace b i layout.backing
  scratch : s.reg 10 = b.scratch
  event : s.reg 11 = b.event
  initial : Encoded b i s.mem.read8
  apart : ∀ q, source b i q → ∀ j < 104, q ≠ frameSP s + BitVec.ofNat 64 j
  endpoint : MoveMapping layout p (endpointSite l s b)
  payload : MoveMapping layout p (payloadSite l s b i)
  view : VirtualState layout m (toEndpoint l s)
  ready : Entry p (target l s.pc .copyEndpoint) m

theorem Start.data (a : Start layout l b i p s m) :
    Encoded b i (toEndpoint l s).mem.read8 := by
  obtain ⟨_,_,_,_,_,_,_,_,mem⟩ := entry_shape l s
  rw [mem]
  apply a.initial.transfer
  intro q hq
  have old := RecordChange.RISCV64.preserved s q (a.apart q hq)
  rw [(RecordChange.RISCV64.open_frame s).memory] at old
  exact old

theorem Start.first (a : Start layout l b i p s m) : MoveEntry (endpointSite l s b) p m :=
  endpoint_entry b l s a.scratch a.event a.view.regs a.ready

structure Prepared (layout : TranslatedMemory) (l : LinkLayout) (b : Buffers) (i : Input)
    (p : Placement) (s t : CPU) (o : RegisterMachine) : Prop where
  family : familyWord t = i.sender.family
  next : MoveEntry (payloadSite l s b i) p o
  view : VirtualState layout o (toPayload l s.pc (normalized t))
  memory : (toPayload l s.pc (normalized t)).mem = packetMemory (normalize t.mem b.scratch) b
  pointer : (toPayload l s.pc (normalized t)).reg 18 = b.scratch+8080
  scratch : (toPayload l s.pc (normalized t)).reg 26 = b.scratch

theorem Start.prepare (a : Start layout l b i p s m)
    (first : Call (target l s.pc .copyEndpoint) m n xs)
    (project : t = projection layout n (toEndpoint l s))
    (view : VirtualState layout o (toPayload l s.pc (normalized t)))
    (ready : Entry p (target l s.pc .copyPacket) o) : Prepared layout l b i p s t o := by
  have steps := a.first.project first a.view a.endpoint
  dsimp only at steps
  rw [← project] at steps
  obtain ⟨copied,pc,sp,ev,_,ctx⟩ := steps
  obtain ⟨_,_,_,root,event,_⟩ := entry_shape l s
  have ptr := ctx.trans (root.trans a.scratch)
  have src := ev.trans (event.trans a.event)
  have family : familyWord t = i.sender.family := by
    rw [familyWord,ptr]
    exact (a.data.copy_from copied).family
  obtain ⟨ip,mem,top,arg,reg⟩ := normalize_effect t s.pc pc
  rw [ptr] at mem
  have data : Encoded b i (normalized t).mem.read8 := by
    rw [mem]
    exact (a.space.normalized a.data copied).1
  obtain ⟨next,writes,packet,scratch,_⟩ := payload_entry l s.pc (normalized t) ip
    (reg.trans ptr) (arg.trans src) a.valid data a.space.count view.regs ready
  rw [top,sp] at next
  rw [mem] at writes
  exact ⟨family,next,view,writes,packet,scratch⟩

theorem Prepared.copied (h : Prepared layout l b i p s t o) (a : Start layout l b i p s m)
    (first : Call (target l s.pc .copyEndpoint) m n xs)
    (project : t = projection layout n (toEndpoint l s))
    (second : Call (target l s.pc .copyPacket) o z ys) :
    let u := projection layout z (toPayload l s.pc (normalized t))
    Stored b i u.mem ∧ u.pc = s.pc+112 ∧ u.reg 2 = frameSP s ∧ u.reg 26 = b.scratch ∧
      u.reg 18 = b.scratch+8080 := by
  have begin := (a.first.project first a.view a.endpoint).1
  rw [← project] at begin
  obtain ⟨copy,pc,sp,_,ptr,ctx⟩ := h.next.project second h.view a.payload
  refine ⟨a.space.both (n := t.mem) (u := (toPayload l s.pc (normalized t)).mem)
    a.valid a.data begin ?_ copy,pc,sp,ctx.trans h.scratch,ptr.trans h.pointer⟩
  rw [h.memory]
  exact fun _ _ => rfl

end Discv5.OnDatagram.RISCV64
