import ImportedProofs.Secp256k1Sign.StepLaunchX86_64
import Equal.Discv5OnDatagramX86_64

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


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

/-- Machine grants for the datagram handler. Step supplies the two arguments
and the validity and encoding of the current event. -/
structure StepHost (A : Authority) (l : LinkLayout) (d : PacketDecode.X86_64.Program) (b : Buffers) (i : Input) (f g : Grants) (s : X86.Cpu) where
  space : CopySpace b i id
  live : s.ms = none
  endpoint : canonical (target l s.rip .copyEndpoint) = true
  packet : canonical (target l s.rip .copyPacket) = true
  branch : canonical (s.rip+61) = true
  apart : ∀ q, source b i q → 48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat
  push : ∀ q, source b i q ∨ retained b q → ∀ j : Fin 8,
    q ≠ s.regs.rsp - 64 + BitVec.ofNat 64 j.val
  ready : Entry f (toEndpoint l s)
  next : NextCopy l g s
  off : HeaderSpace b s
  state : (byteView s.mem).read64 (b.scratch+8) = b.state
  hit : canonical (target l s.rip .packetDecode) = true
  link : d.wrapper = target l s.rip .packetDecode
  decoder : Authority
  load : ∀ t u xs ys, CopiedPacket l b i f g s t u xs ys →
    PacketDecode.X86_64.DatagramLoader d decoder (toDecoder l u) i.inbound
  tick : Nat
  schedule : ∀ u (a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)), a.entry.call.Environment
  route : ∀ t u xs ys, CopiedPacket l b i f g s t u xs ys →
    ∀ a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u), a.entry.authority = decoder →
      RouteAccess A s t u a (schedule u a) tick

variable {base : BitVec 64} {size : Nat}

def StepHost.ticket (h : StepHost A l d b i f g s)
    (entered : Step.X86_64.Entered l base b (.datagram i) size s) :
    Ticket A l d b i f g s := by
  have decoded : s.regs.rsi = b.event ∧ i.Valid ∧ Encoded b i s.mem.read := by
    cases entered.data with
    | packet e v i0 => exact ⟨e,v,i0⟩
    | change _ _ _ w => cases w
  obtain ⟨e,v,i0⟩ := decoded
  exact ⟨⟨v, h.space, h.live, h.endpoint, h.packet, h.branch, entered.work, e, i0, h.apart, h.push, h.ready⟩,
    h.next,
    h.off,
    h.state,
    h.hit,
    h.link,
    h.decoder,
    h.load,
    h.tick,
    h.schedule,
    h.route⟩

def StepHost.invocation {params : Parameters}
    (h : StepHost A params.link params.decoder params.buffers i f g s)
    (entered : Step.X86_64.Entered params.link base params.buffers (.datagram i) size s)
    (scope : Crypto.Baseline.BorrowScope) (rights : FrameRights scope s params.buffers) :
    Invocation params :=
  ⟨i, s, A, f, g, h.ticket entered, scope, rights⟩

end Discv5.OnDatagram.X86_64
