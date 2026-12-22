import ImportedProofs.Secp256k1Sign.StepBackX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.Poly1305.X86_64 (DataGrants)

variable {b : Stream} {p n : Nat} {c : Command}

def loopHead (base : Word) (s : Cpu) := s.setRip (base+610)

/-- State needed to resume the event loop at the end of a handler. -/
structure HandlerFrame (P : Word → Prop) (base : Word) (c : Command) (s t : Cpu) (n : Nat) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (afterHandler c)
  cursor : position t = position s
  stop : limit t = limit s
  scratch : t.regs.r13 = s.regs.r13
  stack : t.regs.rsp = s.regs.rsp
  live : t.ms = none
  bytes : ∀ j < n, RecordBuild.Change.window t.mem.read (position s) j =
    RecordBuild.Change.window s.mem.read (position s) j
  kept : ∀ q, P q → t.mem.read q = s.mem.read q

theorem HandlerFrame.remaining (h : HandlerFrame P base c s t n)
    (cur : Cursor s.mem.read (position s) (limit s) b p n es) :
    let u := loopHead base t
    u.rip = base+610 ∧ u.regs.rsp = s.regs.rsp ∧
      u.regs.r13 = s.regs.r13 ∧ Cursor u.mem.read (position u) (limit u) b p n es := by
  refine ⟨rfl,h.stack,h.scratch,?_⟩
  change Cursor t.mem.read (position t) (limit t) b p n es
  rw [h.cursor,h.stop]
  exact cur.transport h.bytes

theorem HandlerFrame.jump {A : Crypto.Baseline.Authority} (h : HandlerFrame P base c s t n)
    (code : Installed l A.executable base t) (target : canonical (base+610) = true)
    (sep : ∀ p, A.executable p → ¬A.writable p) :
    let u := loopHead base t
    Run l A.executable base t (backCode c) u ∧ (∃ events, Replay A t (backCode c) events u) ∧
      Installed l A.executable base u := by
  have eq := back_effect c h.pc h.live target
  have run : Run l A.executable base t (backCode c) (loopHead base t) :=
    ⟨code,back_fragment l c h.pc (by rw [eq];exact h.live),eq⟩
  exact ⟨run,run.replay A rfl sep (by
    simp [backCode,DataGrants,Crypto.Poly1305.X86_64.localAccesses]
    exact ⟨[],rfl,by simp⟩)⟩

end Discv5.Step.X86_64
