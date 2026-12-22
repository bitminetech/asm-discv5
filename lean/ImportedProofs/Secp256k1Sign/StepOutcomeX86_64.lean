import ImportedProofs.Secp256k1Sign.StepOriginsX86_64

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

/-- Reference effects start with the caller's original pointers. Every event has a
    position in the sequence, including shell results that do not invoke a handler. -/
structure Publication (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s x y z v : Cpu) (i : Input) (es : List Event) : Prop where
  valid : Checked i.events 0 i.count es
  capacity : room es.length ≤ i.capacity
  initialized : Initialized (byteView x.mem) s.regs.rdi s.regs.rcx s.regs.r8 i es
  calls : Drained l A base s.regs.rdi s.regs.rcx s.regs.r8 x
    (es.map (dispatch i.node i.events)) y
  queue : (es.map (dispatch i.node i.events)).filterMap id = (Discv5.Step.start i es).work
  deadlines : ∃ w, TimerStage l A base s.regs.rdi s.regs.r8 i es y w ∧
    WakeStage l A base s.regs.rdi s.regs.r8 i w z
  returned : v.mem = z.mem

theorem Committed.publish (c : Committed L K l A base t x y z i es)
    (origin : Origins s t) (ok : i.check = .ready es)
    (exit : Exited l A base s (success z) v i.check.status) :
    Publication l A base s x y z v i es := by
  have ptr := c.start.origins origin
  have first := c.start
  obtain ⟨_,_,layout⟩ := first
  obtain ⟨_,valid,cap⟩ := (ready_iff _ _).mp ok
  have initial := layout.first.stored
  have events := c.events.path
  have last := c.tail.order
  rw [ptr.root,ptr.scratch,ptr.actions] at initial events
  rw [ptr.root,ptr.actions] at last
  have mem := (success_effect c.tail.pc c.tail.live).2.2.2.1
  exact ⟨valid,cap,initial,events,c.events.worklist,last,exit.memory.trans mem⟩

structure Agreement (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s v : Cpu) (i : Input) : Prop where
  status : v.regs.rax = i.check.status
  sizing : v.regs.rax = 1 ↔ i.scratch < 65536 ∨
    ∃ es, Checked i.events 0 i.count es ∧ i.capacity < room es.length
  invalid : v.regs.rax = 3 ↔ 65536 ≤ i.scratch ∧ scan i.events 0 i.count = none
  enough : Sufficient i → v.regs.rax ≠ 1
  failed : v.regs.rax ≠ 0 → Discv5.Step.prepare i = none ∧ RolledBack s v i
  success : ∀ es, i.check = .ready es →
    ∃ a b c, Publication l A base s a b c v i es

theorem Completed.agrees (h : Completed P L K l A base s t x v i)
    (a : Permit P L K l A base s i) : Agreement l A base s v i := by
  refine ⟨h.exit.result,?_,?_,?_,?_,?_⟩
  · rw [h.exit.result,short_iff]
  · rw [h.exit.result,invalid_iff]
  · rw [h.exit.result]; exact Sufficient.not_short
  · rw [h.exit.result]
    exact fun f => ⟨(rejected_iff i).mpr f,h.rollback a f⟩
  · intro es ok
    have exit := h.exit
    cases h.body with
    | reject failed => rw [ok] at failed; exact False.elim (failed rfl)
    | commit ready path =>
      rw [ok] at ready
      cases ready
      exact ⟨_,_,_,path.publish (h.survey.origins a ok) ok exit⟩

end Discv5.Step.X86_64
