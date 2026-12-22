import ImportedProofs.Secp256k1Sign.StepSeedStageX86_64
import ImportedProofs.Secp256k1Sign.StepEventRunX86_64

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

variable {K : Word → Prop} {z v : Cpu}

structure QueueGrant (P K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s z : Cpu) (i : Input) : Prop where
  text : RecordBuild.Change.covers P base (bytes l).length
  capacity : ∀ j < 8, P (s.regs.r14 + BitVec.ofNat 64 j)
  keep : ∀ p, StreamBytes (byteView s.mem) s.regs.r12 i.count p → P p
  space : QueueSpace s.regs.rbx s.regs.r13 s.regs.r14
  apart : ∀ p, Within (firstEvent (byteView z.mem) z.regs.r12) i.count p → ¬Within (z.regs.r14+8) 16 p
  saved : ∀ p, K p → P p ∧ ¬Within (z.regs.r14+8) 16 p
  offset : ∀ j < 8, ¬Within (z.regs.r14+8) 16 (z.regs.r12+8+BitVec.ofNat 64 j)
  sep : ∀ p, A.executable p → ¬A.writable p
  data : DataGrants A queueCode z
  slot : ∀ j < 8, P (s.regs.rsp + BitVec.ofNat 64 j)
  save : ∀ p, Within z.regs.rsp 8 p → ¬Within (z.regs.r14+8) 16 p

structure LaidOut (K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s z v : Cpu) (i : Input) (es : List Event) : Prop where
  path : Run l A.executable base z queueCode v ∧ (∃ events, Replay A z queueCode events v)
  queue : Queued base z v
  first : FirstRound base v i es
  stop : limit v = limit s
  stack : v.regs.rsp = s.regs.rsp
  root : v.regs.rbx = s.regs.rbx
  scratch : v.regs.r13 = s.regs.r13
  actions : v.regs.r14 = s.regs.r14
  code : Installed l A.executable base v
  live : v.ms = none
  stable : Stable K s v

theorem Seeded.queue (h : Seeded P l A base s t z i es)
    (initial : s.rip = base+537 ∧ s.ms = none ∧ Installed l A.executable base s) (g : QueueGrant P K l A base s z i)
    (ok : i.check = .ready es) (size : (actionSize s).toNat = i.capacity)
    (src : Restart (byteView s.mem) s.regs.r12 (limit s) i es) :
    ∃ v, LaidOut K l A base s z v i es := by
  have loaded : Installed l A.executable base z := by
    have c := initial.2.2
    exact ⟨c.fit,fun k hk => (h.frame.memory _ (g.text k hk)).trans (c.loaded k hk),c.executable⟩
  obtain ⟨path,q,_,code,after⟩ := queue_fetch h.pc h.frame.live g.offset loaded g.sep g.data
  have first := q.begin h.frame ok size g.capacity h.clock h.digest src g.keep g.space g.apart g.slot g.save
  refine ⟨_,⟨path,after⟩,q,first,?_,?_,?_,?_,?_,code,q.live,?_⟩
  · have mid : limit z = limit s := by
      rw [limit,limit,h.frame.stack]
      exact same_word _ _ _ (fun k hk => h.frame.memory _ (g.slot k hk))
    have stack : (execute queueCode z).regs.rsp = z.regs.rsp := by rw [q.regs];rfl
    rw [← mid,limit,limit,stack]
    apply same_word
    intro j hj
    rw [← byteView_read,← byteView_read,q.memory]
    exact Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ (g.save _ ⟨j,hj,rfl⟩))
  · rw [q.regs]; exact h.frame.stack
  · rw [q.regs]; exact h.frame.node
  · rw [q.regs]; exact h.frame.scratch
  · rw [q.regs]; exact h.frame.actions
  · intro p hp
    obtain ⟨kept,apart⟩ := g.saved p hp
    rw [← byteView_read,q.memory]
    exact (Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ apart)).trans
      ((byteView_read _ _).trans (h.frame.memory p kept))

end Discv5.Step.X86_64
