import ImportedProofs.Secp256k1Sign.StepDigestPairX86_64
import ImportedProofs.Secp256k1Sign.StepInspectionX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {L K Q M R : Word → Prop} {x y : Cpu} {j : Input}

theorem Survey.tick_origin (h : Survey P l A base s t i)
    (a : Permit P L K l A base s i) (ok : i.check = .ready es) :
    t.regs.rbp = s.regs.rsi := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s a.entry.live
  have test := a.entry.fetch.2.2.1
  have r : Range (testedScratch s) (scanning s) := range_effect _ a.entry.fetch.2.2.2.1
  refine frame.tick.trans ?_
  rw [r.args,test]; exact f.tick

/-- The caller fixes the public buffer placement, descriptor offset and return address.
    Key bytes and entropy may differ. -/
structure PublicCall (s t : Cpu) (i j : Input) : Prop where
  request : SameRequest i j
  state : s.regs.rdi = t.regs.rdi
  tick : s.regs.rsi = t.regs.rsi
  events : s.regs.rdx = t.regs.rdx
  scratch : s.regs.rcx = t.regs.rcx
  output : s.regs.r8 = t.regs.r8
  stack : s.regs.rsp = t.regs.rsp
  back : IDVerify.X86_64.CallerABI.returnPC s = IDVerify.X86_64.CallerABI.returnPC t
  offset : 65536 ≤ i.scratch → start (testedScratch s) = start (testedScratch t)

theorem PublicCall.refl (s : Cpu) (i : Input) : PublicCall s s i i :=
  ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem PublicCall.frames (pub : PublicCall s x i j)
    (a : Permit P L K l A base s i) (b : Permit Q M R l A base x j)
    (h : Survey P l A base s t i) (k : Survey Q l A base x y j)
    (ok : i.check = .ready es) :
    t.regs.rbx = y.regs.rbx ∧ t.regs.rbp = y.regs.rbp ∧
    t.regs.rsp = y.regs.rsp := by
  have ready := pub.request.check.symm.trans ok
  exact ⟨(h.origins a ok).root.trans (pub.state.trans (k.origins b ready).root.symm),
    (h.tick_origin a ok).trans (pub.tick.trans (k.tick_origin b ready).symm),
    by rw [h.stack,k.stack,pub.stack]⟩

end Discv5.Step.X86_64
