import ImportedProofs.Secp256k1Sign.StepPathRISCV64
import ImportedProofs.Secp256k1Sign.StepGuarantees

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

variable {K L : Word → Prop} {x y z v : CPU}

structure Origins (s t : CPU) : Prop where
  root : (t.reg 9) = (s.reg 10)
  scratch : (t.reg 20) = (s.reg 13)
  actions : (t.reg 21) = (s.reg 14)

theorem Survey.origins (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    Origins s t := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [a.entry.pc])
  have test : Kept (opened s) (testedScratch s) := (scratch_effect _ base ip).2.2
  have r : Range (testedScratch s) (scanning s) := range_effect _
  refine ⟨frame.node.trans ?_,frame.scratch.trans ?_,frame.actions.trans ?_⟩
  · exact r.node.trans (test.node.trans f.node)
  · exact (r.args 20 (by decide) (by decide)).trans ((test.args 20 (by decide)).trans f.scratch)
  · exact (r.args 21 (by decide) (by decide)).trans ((test.args 21 (by decide)).trans f.actions)

theorem PreparedRun.origins (r : PreparedRun L K l base t v i es)
    (h : Origins s t) : Origins s v := by
  obtain ⟨_,_,q⟩ := r
  exact ⟨q.root.trans h.root,q.scratch.trans h.scratch,q.actions.trans h.actions⟩

end Discv5.Step.RISCV64
