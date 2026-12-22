import ImportedProofs.Secp256k1Sign.StepLaunchARM64
import Equal.Discv5OnDatagramARM64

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


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

/-- Machine grants for the datagram handler. Step supplies the two arguments
and the validity and encoding of the current event. -/
structure StepHost (l : LinkLayout) (d : Decoder) (b : Buffers) (i : Input) (s : Arm64.State) where
  space : CopySpace b i id
  frame : SaveAccess s
  apart : ∀ q, source b i q → 96 ≤ (q - (s.sp - 96)).toNat
  ready : Entry (toEndpoint l s)
  next : NextCopy l i s
  off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat
  state : s.mem.read64 (b.scratch+8) = b.state
  access : ∀ t u xs ys, CopiedPacket l b i s t u xs ys → BlockAccess u .decode
  copy : (⟨d.copy,48⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))
  loadBE : (⟨d.loadBE,32⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))
  load : ∀ t u xs ys, CopiedPacket l b i s t u xs ys →
    PacketDecode.ARM64.DatagramLoader (target l s.pc .packetDecode) d.copy d.ctr d.loadBE d.calls
      (toDecoder l u) i.inbound
  tick : Nat
  schedule : ∀ u (a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)), a.entry.call.Environment
  route : ∀ t u xs ys, CopiedPacket l b i s t u xs ys →
    ∀ a : Landing d l s.pc (s.sp-96) b i (toDecoder l u),
      RouteAccess s t u a (schedule u a) tick

variable {base : BitVec 64} {size : Nat}

def StepHost.ticket (h : StepHost l d b i s)
    (entered : Step.ARM64.Entered l base b (.datagram i) size s) :
    Ticket l d b i s := by
  have decoded : s.readReg64 .x1 = b.event ∧ i.Valid ∧ Encoded b i s.mem.read8 := by
    cases entered.data with
    | packet e v i0 => exact ⟨e,v,i0⟩
    | change _ _ _ w => cases w
  obtain ⟨e,v,i0⟩ := decoded
  exact ⟨⟨v, h.space, h.frame, entered.work, e, i0, h.apart, h.ready⟩,
    h.next,
    h.off,
    h.state,
    h.access,
    h.copy,
    h.loadBE,
    h.load,
    h.tick,
    h.schedule,
    h.route⟩

def StepHost.invocation {params : Parameters}
    (h : StepHost params.link params.decoder params.buffers i s)
    (entered : Step.ARM64.Entered params.link base params.buffers (.datagram i) size s)
    (scope : Crypto.Baseline.BorrowScope) (rights : FrameRights scope s params.buffers) :
    Invocation params :=
  ⟨i, s, h.ticket entered, scope, rights⟩

end Discv5.OnDatagram.ARM64
