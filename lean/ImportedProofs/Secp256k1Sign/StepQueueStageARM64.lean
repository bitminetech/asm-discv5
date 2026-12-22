import ImportedProofs.Secp256k1Sign.StepSeedStageARM64
import ImportedProofs.Secp256k1Sign.StepEventRunARM64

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

variable {K : Word → Prop} {z v : State}

structure QueueGrant (P K : Word → Prop) (l : LinkLayout) (base : Word)
    (s z : State) (i : Input) : Prop where
  text : Protects P l base
  capacity : ∀ j < 8, P ((s.readReg64 (.gpr 23)) + BitVec.ofNat 64 j)
  keep : ∀ p, StreamBytes s.mem (s.readReg64 .x21) i.count p → P p
  space : QueueSpace (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23))
  apart : ∀ p, Within (firstEvent z.mem (z.readReg64 .x21)) i.count p → ¬Within ((z.readReg64 (.gpr 23))+8) 16 p
  saved : ∀ p, K p → P p ∧ ¬Within ((z.readReg64 (.gpr 23))+8) 16 p
  access : QueueAccess z

structure LaidOut (K : Word → Prop) (l : LinkLayout) (base : Word)
    (s z v : State) (i : Input) (es : List Event) : Prop where
  path : Run l base z (decodedEvents queueCode z) v
  queue : Queued base z v
  first : FirstRound base v i es
  stack : v.sp = s.sp
  root : (v.readReg64 .x19) = (s.readReg64 .x19)
  scratch : (v.readReg64 (.gpr 22)) = (s.readReg64 (.gpr 22))
  actions : (v.readReg64 (.gpr 23)) = (s.readReg64 (.gpr 23))
  code : (image l base).CodeLoaded v.mem
  live : v.status = .Running
  stable : Stable K s v

theorem Seeded.queue (h : Seeded P l base s t z i es)
    (initial : s.pc = base+496 ∧ s.status = .Running ∧ (image l base).CodeLoaded s.mem) (g : QueueGrant P K l base s z i)
    (ok : i.check = .ready es) (size : (actionSize s).toNat = i.capacity)
    (src : Restart s.mem (s.readReg64 .x21) (limit s) i es) :
    ∃ v, LaidOut K l base s z v i es := by
  have loaded : (image l base).CodeLoaded z.mem := h.frame.loaded g.text initial.2.2
  obtain ⟨path,q,_,code⟩ := queue_fetch h.pc g.access (h.frame.live.trans initial.2.1) loaded
  have first := q.begin h.frame ok size g.capacity h.clock h.digest src g.keep g.space g.apart
  refine ⟨_,path,q,first,?_,?_,?_,?_,code,q.live.trans (h.frame.live.trans initial.2.1),?_⟩
  · exact q.stack.trans h.frame.stack
  · exact (q.args 19 (by decide) (by decide)).trans h.frame.node
  · exact (q.args 22 (by decide) (by decide)).trans h.frame.scratch
  · exact (q.args 23 (by decide) (by decide)).trans h.frame.actions
  · intro p hp
    obtain ⟨kept,apart⟩ := g.saved p hp
    rw [q.memory]
    exact (Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ apart)).trans
      (read8_of_cell _ (h.frame.cells p kept))

end Discv5.Step.ARM64
