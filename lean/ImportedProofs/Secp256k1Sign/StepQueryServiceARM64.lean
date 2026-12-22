import ImportedProofs.Secp256k1Sign.StepQueryResumeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LookupStart.ARM64

variable {buf : OnDatagram.Buffers} {size n : Nat}

variable {target : Vector UInt8 32}

def QueryAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (target : Vector UInt8 32) (n : Nat) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ c : Driver b d book msg code (invoke l base (.lookup target) s),
      (∀ q, unread P s n q → code q) ∧
      StepHost b d book msg code (invoke l base (.lookup target) s) ∧
      (LookupStart.ARM64.Start b d book msg code (invoke l base (.lookup target) s) → Boundary c)

def QueryRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (target : Vector UInt8 32) (t : State) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ c : Driver b d book msg code (invoke l base (.lookup target) s),
      Boundary c ∧ ∃ events out, Execution c events out ∧
        Settlement c events out ∧ RaceFree c events out ∧
        t = out

theorem QueryAccess.run (g : QueryAccess P l base buf s target n)
    (entered : Entered l base buf (.lookup target) size (invoke l base (.lookup target) s)) :
    ∃ t, QueryRun l base buf s target t ∧ HandlerFrame P base (.lookup target) s t n := by
  obtain ⟨b,d,book,msg,code,root,actions,scratch,typed,c,
    retained,host,grants⟩ := g
  have safe := grants (host.start entered scratch typed)
  obtain ⟨events,out,run,settle,free,frame⟩ := safe.step entered retained
  exact ⟨_,⟨b,d,book,msg,code,root,actions,scratch,typed,c,
    safe,events,out,run,settle,free,rfl⟩,frame⟩

end Discv5.Step.ARM64
