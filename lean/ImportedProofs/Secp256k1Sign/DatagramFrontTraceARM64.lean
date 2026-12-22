import ImportedProofs.Secp256k1Sign.DatagramFrontARM64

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


variable {base stack : Word} {part : Block}

theorem AtSite.public (a : AtSite base stack part s) (c : AtSite base stack part t)
    (l : LinkLayout) (same : SameInputs s t part) :
    decodedEvents (block l part) s = decodedEvents (block l part) t :=
  block_public l part base a.pc (c.pc.trans a.pc.symm) (a.top.trans c.top.symm) a.access c.access same

def frontEvents (l : LinkLayout) (s t u : State) :=
  (decodedEvents (block l .entry) s,
   decodedEvents (block l (.call .copyEndpoint)) (runDecoded prepare s),
   decodedEvents (block l .family) t,
   if familyWord t = 4#64 then decodedEvents (block l .clear) (dispatch t) else [],
   decodedEvents (block l .packet) (normalized t),
   decodedEvents (block l (.call .copyPacket)) (runDecoded packetArgs (normalized t)),
   decodedEvents (block l .decode) u,
   decodedEvents (block l (.call .packetDecode)) (runDecoded decodeArgs u))

theorem FrontFields.public {j : Input} {x y w : State} (a : FrontFields base stack b i s t u)
    (c : FrontFields base stack b j x y w) (l : LinkLayout)
    (same : i.sender.family = 4#64 ↔ j.sender.family = 4#64) :
    frontEvents l s t u = frontEvents l x y w := by
  have eq : familyWord t = 4#64 ↔ familyWord y = 4#64 := by rw [a.family,c.family];exact same
  have enter := a.enter.public c.enter l trivial
  have first := a.first.public c.first l trivial
  have test := a.test.public c.test l ⟨a.read.trans c.read.symm,eq⟩
  have stage := a.stage.public c.stage l ⟨a.ctx.trans c.ctx.symm,a.event.trans c.event.symm⟩
  have second := a.second.public c.second l trivial
  have decode := a.decode.public c.decode l (a.scratch.trans c.scratch.symm)
  have last := a.last.public c.last l trivial
  unfold frontEvents
  rw [enter,first,test,stage,second,decode,last]
  by_cases four : familyWord t = 4#64
  · rw [if_pos four,if_pos (eq.mp four),
      (a.clear four).public (c.clear (eq.mp four)) l (a.zero.trans c.zero.symm)]
  · rw [if_neg four,if_neg (mt eq.mpr four)]

end Discv5.OnDatagram.ARM64
