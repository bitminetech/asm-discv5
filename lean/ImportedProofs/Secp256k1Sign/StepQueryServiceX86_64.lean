import ImportedProofs.Secp256k1Sign.StepQueryResumeX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LookupStart.X86_64

variable {buf : OnDatagram.Buffers} {size n : Nat} {A : Crypto.Baseline.Authority}

variable {target : Vector UInt8 32}

def QueryAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (target : Vector UInt8 32) (n : Nat) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ auth : MsgFinish.X86_64.Authority,
    ∃ c : Driver b d book msg code (invoke l base (.lookup target) s),
      (∀ q, unread P s n q → code q) ∧
      StepHost b d book msg code (invoke l base (.lookup target) s) ∧
      (LookupStart.X86_64.Start b d book msg code (invoke l base (.lookup target) s) → Boundary auth c)

def QueryRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (target : Vector UInt8 32) (t : Cpu) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ auth : MsgFinish.X86_64.Authority,
    ∃ c : Driver b d book msg code (invoke l base (.lookup target) s),
      Boundary auth c ∧ ∃ events out, Execution c events out ∧
        Settlement auth c events out ∧ RaceFree auth c events out ∧
        t = out

theorem QueryAccess.run (g : QueryAccess P l base buf s target n)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (entered : Entered l base buf (.lookup target) size (invoke l base (.lookup target) s)) :
    ∃ t, QueryRun l base buf s target t ∧ HandlerFrame P base (.lookup target) s t n := by
  obtain ⟨b,d,book,msg,code,root,actions,scratch,typed,auth,c,
    retained,host,grants⟩ := g
  have safe := grants (host.start entered scratch typed)
  obtain ⟨events,out,run,settle,free,frame⟩ := safe.step entered off retained
  exact ⟨_,⟨b,d,book,msg,code,root,actions,scratch,typed,auth,c,
    safe,events,out,run,settle,free,rfl⟩,frame⟩

end Discv5.Step.X86_64
