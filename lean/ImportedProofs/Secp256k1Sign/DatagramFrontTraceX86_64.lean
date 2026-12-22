import ImportedProofs.Secp256k1Sign.DatagramFrontX86_64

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


open Crypto.P256.PointLoad.X86_64 (parentTrace)

variable {base stack : Word} {part : Block}

theorem AtSite.public (a : AtSite base stack part s) (c : AtSite base stack part t)
    (l : LinkLayout) (same : SameInputs s t part) :
    parentTrace (block l part) s = parentTrace (block l part) t :=
  block_public l part a.live c.live (a.pc.trans c.pc.symm) same

def frontEvents (l : LinkLayout) (s t u : Cpu) :=
  (parentTrace (block l .entry) s,
   parentTrace (block l (.call .copyEndpoint)) (execute prepare s),
   parentTrace (block l .family) t,
   if familyWord t = 4#64 then parentTrace (block l .clear) (execute familyTest t) else [],
   parentTrace (block l .packet) (normalized t),
   parentTrace (block l (.call .copyPacket)) (execute packetArgs (normalized t)),
   parentTrace (block l .decode) u,
   parentTrace (block l (.call .packetDecode)) (execute decodeArgs u))

theorem FrontFields.public {j : Input} {x y w : Cpu} (a : FrontFields base stack b i s t u)
    (c : FrontFields base stack b j x y w) (l : LinkLayout)
    (same : i.sender.family = 4#64 ↔ j.sender.family = 4#64) :
    frontEvents l s t u = frontEvents l x y w := by
  have eq : familyWord t = 4#64 ↔ familyWord y = 4#64 := by rw [a.family,c.family];exact same
  have enter := a.enter.public c.enter l (a.enter.top.trans c.enter.top.symm)
  have first := a.first.public c.first l (a.first.top.trans c.first.top.symm)
  have test := a.test.public c.test l (a.read.trans c.read.symm)
  have stage := a.stage.public c.stage l ⟨a.ctx.trans c.ctx.symm,a.event.trans c.event.symm⟩
  have second := a.second.public c.second l (a.second.top.trans c.second.top.symm)
  have decode := a.decode.public c.decode l (a.scratch.trans c.scratch.symm)
  have last := a.last.public c.last l (a.last.top.trans c.last.top.symm)
  unfold frontEvents
  rw [enter,first,test,stage,second,decode,last]
  by_cases four : familyWord t = 4#64
  · rw [if_pos four,if_pos (eq.mp four),
      (a.clear four).public (c.clear (eq.mp four)) l (a.zero.trans c.zero.symm)]
  · rw [if_neg four,if_neg (mt eq.mpr four)]

end Discv5.OnDatagram.X86_64
