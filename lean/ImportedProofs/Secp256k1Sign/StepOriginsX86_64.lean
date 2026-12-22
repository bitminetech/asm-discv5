import ImportedProofs.Secp256k1Sign.StepPathX86_64
import ImportedProofs.Secp256k1Sign.StepGuarantees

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

variable {K L : Word → Prop} {x y z v : Cpu}

structure Origins (s t : Cpu) : Prop where
  root : t.regs.rbx = s.regs.rdi
  scratch : t.regs.r13 = s.regs.rcx
  actions : t.regs.r14 = s.regs.r8

theorem Survey.origins (h : Survey P l A base s t i)
    (a : Permit P L K l A base s i) (ok : i.check = .ready es) :
    Origins s t := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s a.entry.live
  have test := a.entry.fetch.2.2.1
  have r : Range (testedScratch s) (scanning s) := range_effect _ a.entry.fetch.2.2.2.1
  refine ⟨frame.node.trans ?_,frame.scratch.trans ?_,frame.actions.trans ?_⟩
  · rw [r.args,test]; exact f.node
  · rw [r.args,test]; exact f.scratch
  · rw [r.args,test]; exact f.actions

theorem PreparedRun.origins (r : PreparedRun L K l A base t v i es)
    (h : Origins s t) : Origins s v := by
  obtain ⟨_,_,q⟩ := r
  exact ⟨q.root.trans h.root,q.scratch.trans h.scratch,q.actions.trans h.actions⟩

end Discv5.Step.X86_64
