import ImportedProofs.Secp256k1Sign.DatagramResumeX86_64
import ImportedProofs.Secp256k1Sign.DatagramPublicX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}

structure Start (l : LinkLayout) (b : Buffers) (i : Input) (f : Grants) (s : Cpu) : Prop where
  valid : i.Valid
  space : CopySpace b i id
  live : s.ms = none
  endpoint : canonical (target l s.rip .copyEndpoint) = true
  packet : canonical (target l s.rip .copyPacket) = true
  branch : canonical (s.rip+61) = true
  scratch : s.regs.rdi = b.scratch
  event : s.regs.rsi = b.event
  initial : Encoded b i s.mem.read
  apart : ∀ q, source b i q → 48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat
  push : ∀ q, source b i q ∨ retained b q → ∀ j : Fin 8,
    q ≠ s.regs.rsp - 64 + BitVec.ofNat 64 j.val
  ready : Entry f (toEndpoint l s)

theorem Start.data (a : Start l b i f s) : Encoded b i (byteView (toEndpoint l s).mem).read8 := by
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape l s a.live a.endpoint
  rw [byte_reader,mem]
  apply a.initial.transfer
  intro q hq
  rw [store64_outside _ _ _ _ (a.apart q hq).2,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ (a.apart q hq).1

theorem Start.first (a : Start l b i f s) :
    MoveEntry (b.fromSite (target l s.rip .copyEndpoint) (s.rip+38) (s.regs.rsp-64))
      f (toEndpoint l s) :=
  endpoint_entry b l s a.live a.endpoint a.scratch a.event a.ready

structure Prepared (l : LinkLayout) (b : Buffers) (i : Input) (g : Grants) (s t : Cpu) : Prop where
  family : familyWord t = i.sender.family
  next : MoveEntry (b.dataSite (target l s.rip .copyPacket) (s.rip+109) (s.regs.rsp-64) i.packet.size)
    g (toPayload l (normalized t))
  memory : byteView (toPayload l (normalized t)).mem =
    (packetMemory (normalize (byteView t.mem) b.scratch) b).write64 (s.regs.rsp-64) (s.rip+109)
  pointer : (toPayload l (normalized t)).regs.rbp = b.scratch+8080
  scratch : (toPayload l (normalized t)).regs.r15 = b.scratch

theorem Start.prepare (a : Start l b i f s) (first : Completed (toEndpoint l s) t xs)
    (ready : Entry g (toPayload l (normalized t))) : Prepared l b i g s t := by
  obtain ⟨copied,pc,sp,live,kept,_⟩ := a.first.result first
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape l s a.live a.endpoint
  have ctx : t.regs.r15 = b.scratch :=
    (congrArg (fun q : Cpu => q.regs.r15) kept).trans (ptr.trans a.scratch)
  have event : t.regs.rbx = b.event :=
    (congrArg (fun q : Cpu => q.regs.rbx) kept).trans (ev.trans a.event)
  have data := a.data
  rw [byte_reader] at data
  have view := data.copy_from copied
  rw [← byte_reader t] at view
  have family : familyWord t = i.sender.family := by
    rw [familyWord,ctx,byteView_read64]
    exact view.family
  obtain ⟨ip,mem,ok,regs,_⟩ := normalize_effect t s.rip pc live a.branch
  rw [ctx] at mem
  have src : Encoded b i (byteView (normalized t).mem).read8 := by
    rw [mem]
    exact (a.space.normalized a.data (by rw [byte_reader,byte_reader]; exact copied)).1
  have top : (normalized t).regs.rsp - 8 = s.regs.rsp - 64 := by
    rw [regs,sp,BitVec.add_sub_cancel]
    rfl
  obtain ⟨entry,writes,packet,root,_⟩ := payload_entry l s.rip (normalized t) ip ok a.packet
    (by rw [regs]; exact ctx) (by rw [regs]; exact event) a.valid src a.space.count ready
  rw [top] at entry
  rw [mem,top] at writes
  exact ⟨family,entry,writes,packet,root⟩

theorem Prepared.copied (p : Prepared l b i g s t) (a : Start l b i f s)
    (first : Completed (toEndpoint l s) t xs)
    (second : Completed (toPayload l (normalized t)) u ys) :
    Stored b i (byteView u.mem) ∧ u.rip = s.rip+109 ∧
      u.regs.rsp = s.regs.rsp-64+8 ∧ u.ms = none ∧
      u.regs.r15 = b.scratch ∧ u.regs.rbp = b.scratch+8080 := by
  obtain ⟨_,pc,sp,live,kept,_⟩ := p.next.result second
  exact ⟨copies a.valid a.space a.data a.first first p.memory a.push p.next second,pc,sp,live,
    (congrArg (fun q : Cpu => q.regs.r15) kept).trans p.scratch,
    (congrArg (fun q : Cpu => q.regs.rbp) kept).trans p.pointer⟩

end Discv5.OnDatagram.X86_64
