import ImportedProofs.Secp256k1Sign.StepDigestPairARM64
import ImportedProofs.Secp256k1Sign.StepInspectionARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {L K Q M R : Word → Prop} {x y : State} {j : Input}

theorem Survey.tick_origin (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    (t.readReg64 .x20) = (s.readReg64 .x1) := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s a.entry.frame
  have test := a.entry.fetch.2.2.2.1
  have data := (a.survey.scan space).stream
  have r : Range (testedScratch s) (scanning s) := range_effect _ data.offset data.size
  exact frame.tick.trans ((r.args 20 (by decide) (by decide)).trans ((test.args 20 (by decide)).trans f.tick))

/-- The caller fixes the public buffer placement, descriptor offset and return address.
    Key bytes and entropy may differ. -/
structure PublicCall (s t : State) (i j : Input) : Prop where
  request : SameRequest i j
  state : (s.readReg64 .x0) = (t.readReg64 .x0)
  tick : (s.readReg64 .x1) = (t.readReg64 .x1)
  events : (s.readReg64 .x2) = (t.readReg64 .x2)
  scratch : (s.readReg64 .x3) = (t.readReg64 .x3)
  output : (s.readReg64 .x4) = (t.readReg64 .x4)
  stack : s.sp = t.sp
  back : s.readReg64 .lr = t.readReg64 .lr
  offset : 65536 ≤ i.scratch → start (testedScratch s) = start (testedScratch t)

theorem PublicCall.refl (s : State) (i : Input) : PublicCall s s i i :=
  ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem PublicCall.frames (pub : PublicCall s x i j)
    (a : Permit P L K l base s i) (b : Permit Q M R l base x j)
    (h : Survey P l base s t i) (k : Survey Q l base x y j)
    (ok : i.check = .ready es) :
    (t.readReg64 .x19) = (y.readReg64 .x19) ∧ (t.readReg64 .x20) = (y.readReg64 .x20) ∧
    t.sp = y.sp := by
  have ready := pub.request.check.symm.trans ok
  exact ⟨(h.origins a ok).root.trans (pub.state.trans (k.origins b ready).root.symm),
    (h.tick_origin a ok).trans (pub.tick.trans (k.tick_origin b ready).symm),
    by rw [h.stack,k.stack,pub.stack]⟩

end Discv5.Step.ARM64
