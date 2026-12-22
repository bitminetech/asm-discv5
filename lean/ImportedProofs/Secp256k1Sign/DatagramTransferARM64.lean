import ImportedProofs.Secp256k1Sign.DatagramResumeARM64
import ImportedProofs.Secp256k1Sign.DatagramPublicARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}

structure Start (l : LinkLayout) (b : Buffers) (i : Input) (s : State) : Prop where
  valid : i.Valid
  space : CopySpace b i id
  frame : SaveAccess s
  scratch : s.readReg64 .x0 = b.scratch
  event : s.readReg64 .x1 = b.event
  initial : Encoded b i s.mem.read8
  apart : ∀ q, source b i q → 96 ≤ (q - (s.sp - 96)).toNat
  ready : Entry (toEndpoint l s)

theorem Start.data (a : Start l b i s) : Encoded b i (toEndpoint l s).mem.read8 := by
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape l s a.frame
  rw [mem]
  exact a.initial.transfer fun q hq =>
    read8_of_cell _ (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ (a.apart q hq))

theorem Start.first (a : Start l b i s) :
    MoveEntry (b.fromSite (target l s.pc .copyEndpoint) (s.pc+52) (s.sp-96)) (toEndpoint l s) :=
  endpoint_entry b l s a.frame a.scratch a.event a.ready

structure Transfer (l : LinkLayout) (i : Input) (t : State) : Prop where
  read : BlockAccess t .family
  clear : i.sender.family = 4#64 → BlockAccess t .clear
  stage : PacketAccess (normalized t)
  ready : Entry (toPayload l (normalized t))

structure Prepared (l : LinkLayout) (b : Buffers) (i : Input) (s t : State) : Prop where
  family : familyWord t = i.sender.family
  next : MoveEntry (b.dataSite (target l s.pc .copyPacket) (s.pc+120) (s.sp-96) i.packet.size)
    (toPayload l (normalized t))
  memory : (toPayload l (normalized t)).mem = packetMemory (normalize t.mem b.scratch) b
  pointer : (toPayload l (normalized t)).readReg64 .x20 = b.scratch+8080
  scratch : (toPayload l (normalized t)).readReg64 (.gpr 28) = b.scratch

theorem Start.prepare (a : Start l b i s) (first : Completed (toEndpoint l s) t xs)
    (g : Transfer l i t) : Prepared l b i s t := by
  obtain ⟨copied,pc,sp,_,kept,_⟩ := a.first.result first
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape l s a.frame
  have ctx : t.readReg64 (.gpr 28) = b.scratch :=
    (congrArg (fun q : State => q.readReg64 (.gpr 28)) kept).trans (ptr.trans a.scratch)
  have event : t.readReg64 .x19 = b.event :=
    (congrArg (fun q : State => q.readReg64 .x19) kept).trans (ev.trans a.event)
  have family : familyWord t = i.sender.family := by
    rw [familyWord,ctx]
    exact (a.data.copy_from copied).family
  have can : familyWord t = 4#64 → BlockAccess t .clear := fun h => g.clear (family.symm.trans h)
  obtain ⟨ip,mem,_,top,regs⟩ := normalize_effect t s.pc pc g.read can
  rw [ctx] at mem
  have data : Encoded b i (normalized t).mem.read8 := by
    rw [mem]
    exact (a.space.normalized a.data copied).1
  obtain ⟨entry,writes,packet,root,_⟩ := payload_entry l s.pc (normalized t) ip g.stage
    ((regs 28 (by decide)).trans ctx) ((regs 19 (by decide)).trans event) a.valid data
    a.space.count g.ready
  rw [top,sp] at entry
  rw [mem] at writes
  exact ⟨family,entry,writes,packet,root⟩

theorem Prepared.copied (p : Prepared l b i s t) (a : Start l b i s)
    (first : Completed (toEndpoint l s) t xs)
    (second : Completed (toPayload l (normalized t)) u ys) :
    Stored b i u.mem ∧ u.pc = s.pc+120 ∧ u.sp = s.sp-96 ∧ u.status = .Running ∧
      incoming u = b.scratch ∧ u.readReg64 .x20 = b.scratch+8080 := by
  obtain ⟨_,pc,sp,live,kept,_⟩ := p.next.result second
  exact ⟨copies a.valid a.space a.data a.first first p.memory p.next second,pc,sp,live,
    (congrArg (fun q : State => q.readReg64 (.gpr 28)) kept).trans p.scratch,
    (congrArg (fun q : State => q.readReg64 .x20) kept).trans p.pointer⟩

end Discv5.OnDatagram.ARM64
