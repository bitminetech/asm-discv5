import ImportedProofs.Secp256k1Sign.DatagramFrontRunX86_64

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


open Discv5.PacketDecode.X86_64 (stackRegion)

structure Landing (d : PacketDecode.X86_64.Program) (l : LinkLayout) (base sp : Word) (b : Buffers)
    (i : Input) (s : Cpu) where
  entry : DecodeEntry d (decodeSite l base b sp) i s
  valid : i.Valid
  stored : Stored b i (byteView s.mem)
  ctx : s.regs.r15 = b.scratch

variable {d : PacketDecode.X86_64.Program} {base sp : Word}

structure Continuation (a : Landing d l base sp b i s) (env : a.entry.call.Environment)
    (_tick : Nat) : Prop where
  space : DecodeSpace b (stackRegion s)
  peer : ∀ p, retained b p → ∀ j cpu, (env.memory j cpu).read p = cpu.mem.read p
  first : canonical (base+190) = true
  last : canonical (base+203) = true
  exit : canonical (base+208) = true
  hit : ∀ h : Handler, canonical (target l base h.edge) = true
  sep : Apart b.scratch 65536 (sp-8) 8

structure Routed (a : Landing d l base sp b i s) (env : a.entry.call.Environment) (tick : Nat)
    (events : List PacketDecode.X86_64.NativeEvent) (t : Cpu) : Prop where
  run : Decoded a.entry env tick events t
  selected : Selected base sp b i t (decideRoute l t)
  dropped : reference i = none → (decideRoute l t).rip = base+208 ∧
    (byteView (decideRoute l t).mem) = (byteView t.mem)
  delivered : ∀ msg, reference i = some msg →
    Delivered b i msg (byteView (dispatchTo l msg.destination (decideRoute l t)).mem)

theorem Continuation.route {a : Landing d l base sp b i s} {env tick events}
    (h : Continuation a env tick) (run : Decoded a.entry env tick events t) :
    Routed a env tick events t := by
  obtain ⟨pass,drop,send⟩ := run.resume a.valid a.stored h.space h.peer a.ctx
    h.first h.last h.exit h.hit h.sep
  exact ⟨run,pass,drop,send⟩

theorem Continuation.pair {a : Landing d l base sp b i s} {c : Landing d l base sp b i t}
    {env other tick start} (h : Continuation a env tick) (k : Continuation c other start) :
    ∃ x y events, Routed a env tick events x ∧ Routed c other start events y := by
  obtain ⟨x,y,events,left,right⟩ := a.entry.pair c.entry env other tick start
  exact ⟨x,y,events,h.route left,k.route right⟩

theorem CopiedPacket.land (p : CopiedPacket l b i f g s t u xs ys)
    (off : HeaderSpace b s) (state : (byteView s.mem).read64 (b.scratch+8) = b.state)
    (hit : canonical (target l s.rip .packetDecode) = true)
    (prog : PacketDecode.X86_64.Program) (link : prog.wrapper = target l s.rip .packetDecode)
    (auth : Crypto.Baseline.Authority)
    (entry : PacketDecode.X86_64.Entry prog auth (toDecoder l u) i.inbound i.node) :
    ∃ a : Landing prog l s.rip (s.regs.rsp-64+8) b i (toDecoder l u), a.entry.authority = auth := by
  obtain ⟨⟨a,link'⟩,data,ctx⟩ := p.ready off state hit prog link auth entry
  exact ⟨⟨a,p.start.valid,data,ctx⟩,link'⟩

end Discv5.OnDatagram.X86_64
