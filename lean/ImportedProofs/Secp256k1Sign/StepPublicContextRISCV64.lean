import ImportedProofs.Secp256k1Sign.StepDigestPairRISCV64
import ImportedProofs.Secp256k1Sign.StepInspectionRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {L K Q M R : Word → Prop} {x y : CPU} {j : Input}

theorem Survey.tick_origin (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    (t.reg 18) = (s.reg 11) := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [a.entry.pc])
  have test : Kept (opened s) (testedScratch s) := (scratch_effect _ base ip).2.2
  have r : Range (testedScratch s) (scanning s) := range_effect _
  exact frame.tick.trans ((r.args 18 (by decide) (by decide)).trans ((test.args 18 (by decide)).trans f.tick))

/-- The caller fixes the public buffer placement, descriptor offset and return address.
    Key bytes and entropy may differ. -/
structure PublicCall (s t : CPU) (i j : Input) : Prop where
  request : SameRequest i j
  state : (s.reg 10) = (t.reg 10)
  tick : (s.reg 11) = (t.reg 11)
  events : (s.reg 12) = (t.reg 12)
  scratch : (s.reg 13) = (t.reg 13)
  output : (s.reg 14) = (t.reg 14)
  stack : s.reg 2 = t.reg 2
  back : s.reg 1 = t.reg 1
  offset : 65536 ≤ i.scratch → start (testedScratch s) = start (testedScratch t)

theorem PublicCall.refl (s : CPU) (i : Input) : PublicCall s s i i :=
  ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem PublicCall.frames (pub : PublicCall s x i j)
    (a : Permit P L K l base s i) (b : Permit Q M R l base x j)
    (h : Survey P l base s t i) (k : Survey Q l base x y j)
    (ok : i.check = .ready es) :
    (t.reg 9) = (y.reg 9) ∧ (t.reg 18) = (y.reg 18) ∧
    t.reg 2 = y.reg 2 := by
  have ready := pub.request.check.symm.trans ok
  exact ⟨(h.origins a ok).root.trans (pub.state.trans (k.origins b ready).root.symm),
    (h.tick_origin a ok).trans (pub.tick.trans (k.tick_origin b ready).symm),
    by rw [h.stack,k.stack,pub.stack]⟩

end Discv5.Step.RISCV64
