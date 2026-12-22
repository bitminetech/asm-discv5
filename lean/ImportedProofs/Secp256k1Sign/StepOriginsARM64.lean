import ImportedProofs.Secp256k1Sign.StepPathARM64
import ImportedProofs.Secp256k1Sign.StepGuarantees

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

variable {K L : Word → Prop} {x y z v : State}

structure Origins (s t : State) : Prop where
  root : (t.readReg64 .x19) = (s.readReg64 .x0)
  scratch : (t.readReg64 (.gpr 22)) = (s.readReg64 .x3)
  actions : (t.readReg64 (.gpr 23)) = (s.readReg64 .x4)

theorem Survey.origins (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    Origins s t := by
  have space := ((ready_iff _ _).mp ok).1
  have frame := h.checked space
  have f : Opened s (opened s) := open_frame s a.entry.frame
  have test := a.entry.fetch.2.2.2.1
  have data := (a.survey.scan space).stream
  have r : Range (testedScratch s) (scanning s) := range_effect _ data.offset data.size
  refine ⟨frame.node.trans ?_,frame.scratch.trans ?_,frame.actions.trans ?_⟩
  · exact (r.args 19 (by decide) (by decide)).trans ((test.args 19 (by decide)).trans f.node)
  · exact (r.args 22 (by decide) (by decide)).trans ((test.args 22 (by decide)).trans f.scratch)
  · exact (r.args 23 (by decide) (by decide)).trans ((test.args 23 (by decide)).trans f.actions)

theorem PreparedRun.origins (r : PreparedRun L K l base t v i es)
    (h : Origins s t) : Origins s v := by
  obtain ⟨_,_,q⟩ := r
  exact ⟨q.root.trans h.root,q.scratch.trans h.scratch,q.actions.trans h.actions⟩

end Discv5.Step.ARM64
