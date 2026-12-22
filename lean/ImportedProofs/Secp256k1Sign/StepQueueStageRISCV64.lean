import ImportedProofs.Secp256k1Sign.StepSeedStageRISCV64
import ImportedProofs.Secp256k1Sign.StepEventRunRISCV64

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

variable {K : Word → Prop} {z v : CPU}

structure QueueGrant (P K : Word → Prop) (l : LinkLayout) (base : Word)
    (s z : CPU) (i : Input) : Prop where
  text : RecordBuild.Change.covers P base (bytes l).length
  capacity : ∀ j < 8, P ((s.reg 21) + BitVec.ofNat 64 j)
  keep : ∀ p, StreamBytes s.mem (s.reg 19) i.count p → P p
  space : QueueSpace (s.reg 9) (s.reg 20) (s.reg 21)
  apart : ∀ p, Within (firstEvent z.mem (z.reg 19)) i.count p → ¬Within ((z.reg 21)+8) 16 p
  saved : ∀ p, K p → P p ∧ ¬Within ((z.reg 21)+8) 16 p
  offset : ∀ j < 8, ¬Within ((z.reg 21)+8) 16 ((z.reg 19)+8+BitVec.ofNat 64 j)
  rights : Active l base z
  data : Ready (queueCode.map ordinary) z

structure LaidOut (K : Word → Prop) (l : LinkLayout) (base : Word)
    (s z v : CPU) (i : Input) (es : List Event) : Prop where
  path : Run l base z (queueCode.map ordinary) v ∧
    (∃ block : List Site, block.length = (queueCode.map ordinary).length ∧ LogicalLocalPath l base z block v)
  queue : Queued base z v
  first : FirstRound base v i es
  stack : v.reg 2 = s.reg 2
  root : (v.reg 9) = (s.reg 9)
  scratch : (v.reg 20) = (s.reg 20)
  actions : (v.reg 21) = (s.reg 21)
  code : Installed l base v
  stable : Stable K s v

theorem Seeded.queue (h : Seeded P l base s t z i es)
    (initial : s.pc = base+386 ∧ Installed l base s) (g : QueueGrant P K l base s z i)
    (ok : i.check = .ready es) (size : (actionSize s).toNat = i.capacity)
    (src : Restart s.mem (s.reg 19) (s.reg 23) i es) :
    ∃ v, LaidOut K l base s z v i es := by
  have loaded : Installed l base z := by
    exact initial.2.active g.rights (fun k hk => h.frame.memory _ (g.text k hk))
  obtain ⟨path,q,_,code,after⟩ := queue_fetch h.pc g.offset loaded g.data
  have first := q.begin h.frame ok size g.capacity h.clock h.digest src g.keep g.space g.apart
  refine ⟨_,⟨path,after⟩,q,first,?_,?_,?_,?_,code,?_⟩
  · exact q.stack.trans h.frame.stack
  · exact q.node.trans h.frame.node
  · exact (q.args 20 (by decide) (by decide)).trans h.frame.scratch
  · exact (q.args 21 (by decide) (by decide)).trans h.frame.actions
  · intro p hp
    obtain ⟨kept,apart⟩ := g.saved p hp
    rw [q.memory]
    exact (Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ apart)).trans
      (h.frame.memory p kept)

end Discv5.Step.RISCV64
