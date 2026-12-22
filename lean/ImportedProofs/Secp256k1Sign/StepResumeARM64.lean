import ImportedProofs.Secp256k1Sign.StepBackARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {b : Stream} {p n : Nat} {c : Command}

def loopHead (base : Word) (s : State) := s.setPC (base+560)

/-- State needed to resume the event loop at the end of a handler. -/
structure HandlerFrame (P : Word → Prop) (base : Word) (c : Command) (s t : State) (n : Nat) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (afterHandler c)
  cursor : position t = position s
  stop : limit t = limit s
  scratch : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  stack : t.sp = s.sp
  live : t.status = .Running
  bytes : ∀ j < n, RecordBuild.Change.window t.mem.read8 (position s) j =
    RecordBuild.Change.window s.mem.read8 (position s) j
  kept : ∀ q, P q → t.mem.read8 q = s.mem.read8 q

theorem HandlerFrame.remaining (h : HandlerFrame P base c s t n)
    (cur : Cursor s.mem.read8 (position s) (limit s) b p n es) :
    let u := loopHead base t
    u.pc = base+560 ∧ u.sp = s.sp ∧
      u.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ Cursor u.mem.read8 (position u) (limit u) b p n es := by
  refine ⟨rfl,h.stack,h.scratch,?_⟩
  change Cursor t.mem.read8 (position t) (limit t) b p n es
  rw [h.cursor,h.stop]
  exact cur.transport h.bytes

theorem HandlerFrame.jump (h : HandlerFrame P base c s t n) (code : (image l base).CodeLoaded t.mem) :
    Run l base t (decodedEvents (backCode c) t) (loopHead base t) :=
  back_fetch c h.pc code h.live

end Discv5.Step.ARM64
