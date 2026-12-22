import ImportedProofs.Secp256k1Sign.DatagramFrontRunARM64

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



structure Landing (d : Decoder) (l : LinkLayout) (base sp : Word) (b : Buffers)
    (i : Input) (s : State) where
  entry : DecodeEntry d (decodeSite l base b sp) i s
  valid : i.Valid
  stored : Stored b i s.mem
  ctx : s.readReg64 (.gpr 28) = b.scratch

variable {d : Decoder} {base sp : Word}

structure Continuation (a : Landing d l base sp b i s) (env : a.entry.call.Environment)
    (tick : Nat) : Prop where
  space : DecodeSpace b (stackBuffer s)
  peer : ∀ p, retained b p → ∀ j cpu, (env.advance j cpu).mem.cells p = cpu.mem.cells p
  access : ∀ es t, Decoded a.entry env tick es t →
    t.readReg64 .x0 = 0#64 → MessageAccess (checkResult l t)

structure Routed (a : Landing d l base sp b i s) (env : a.entry.call.Environment) (tick : Nat)
    (events : List InstructionObservation) (t : State) : Prop where
  run : Decoded a.entry env tick events t
  selected : Selected base sp b i t (decideRoute l t)
  dropped : reference i = none → (decideRoute l t).pc = base+216 ∧
    (decideRoute l t).mem = t.mem
  delivered : ∀ msg, reference i = some msg →
    Delivered b i msg (dispatchTo l msg.destination (decideRoute l t)).mem

theorem Continuation.route {a : Landing d l base sp b i s} {env tick events}
    (h : Continuation a env tick) (run : Decoded a.entry env tick events t) :
    Routed a env tick events t := by
  obtain ⟨pass,drop,send⟩ := run.resume a.valid a.stored h.space h.peer a.ctx
    (h.access events t run)
  exact ⟨run,pass,drop,send⟩

theorem Continuation.pair {a : Landing d l base sp b i s} {c : Landing d l base sp b i t}
    {env other tick start} (h : Continuation a env tick) (k : Continuation c other start) :
    ∃ x y events, Routed a env tick events x ∧ Routed c other start events y := by
  obtain ⟨x,y,events,left,right⟩ := a.entry.pair c.entry env other tick start
  exact ⟨x,y,events,h.route left,k.route right⟩

theorem CopiedPacket.land (p : CopiedPacket l b i s t u xs ys)
    (off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat)
    (state : s.mem.read64 (b.scratch+8) = b.state) (read : BlockAccess u .decode)
    (g : Decoder)
    (entry : PacketDecode.ARM64.Entry (target l s.pc .packetDecode) g.copy g.ctr g.loadBE g.calls
      (toDecoder l u) i.inbound i.node)
    (copy : (⟨g.copy,48⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode)))
    (load : (⟨g.loadBE,32⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))) :
    Nonempty (Landing g l s.pc (s.sp-96) b i (toDecoder l u)) := by
  obtain ⟨a,data,ctx⟩ := p.ready off state read g entry copy load
  exact ⟨⟨a,p.start.valid,data,ctx⟩⟩

end Discv5.OnDatagram.ARM64
