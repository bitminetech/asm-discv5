import ImportedProofs.Secp256k1Sign.StepQueryResumeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)
open LookupStart.RISCV64

variable {buf : OnDatagram.Buffers} {size n : Nat} {m : RegisterMachine}

variable {target : Vector UInt8 32}

def QueryAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (target : Vector UInt8 32) (n : Nat) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ (layout : TranslatedMemory) (p : Bucket.RISCV64.Placement),
      VirtualState layout m (invoke l base (.lookup target) s) ∧
    ∃ c : Driver p (invoke l base (.lookup target) s).pc b d book msg code m,
      (∀ q, unread P s n q → code q) ∧
      (∀ q, unread P s n q → layout.observed q → layout.backing q = p.physical q) ∧
      (∀ j < 32, let q := LookupStart.RISCV64.source m + BitVec.ofNat 64 j
        layout.observed q ∧ p.physical q = layout.backing q) ∧
      StepHost p (invoke l base (.lookup target) s).pc b d book msg code m ∧
      (LookupStart.RISCV64.Start p (invoke l base (.lookup target) s).pc b d book msg code m → Boundary c)

def QueryRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (target : Vector UInt8 32) (t : CPU) : Prop :=
  ∃ (b : SendMessage.Layout) (d : LookupStart.Input) (book : LookupStart.Directory)
    (msg : SendMessage.Input) (code : Word → Prop), b.state = buf.state ∧
    b.actions.base = buf.actions ∧ buf.scratch = b.scratch.base ∧ d.target = queryId target ∧
    ∃ (layout : TranslatedMemory) (p : Bucket.RISCV64.Placement),
      VirtualState layout m (invoke l base (.lookup target) s) ∧
    ∃ c : Driver p (invoke l base (.lookup target) s).pc b d book msg code m,
      Boundary c ∧ ∃ events out, Execution c events out ∧
        Settlement c events out ∧ RaceFree c events out ∧
        t = projection layout out (invoke l base (.lookup target) s)

theorem QueryAccess.run (g : QueryAccess P l base buf s m target n)
    (entered : Entered l base buf (.lookup target) size (invoke l base (.lookup target) s)) :
    ∃ t, QueryRun l base buf s m target t ∧ HandlerFrame P base (.lookup target) s t n := by
  obtain ⟨b,d,book,msg,code,root,actions,scratch,typed,layout,p,mapped,c,
    retained,mapping,sourceBytes,host,grants⟩ := g
  have safe := grants (host.start mapped sourceBytes entered scratch typed)
  obtain ⟨events,out,run,settle,free,frame⟩ := safe.step entered mapped mapping retained
  exact ⟨_,⟨b,d,book,msg,code,root,actions,scratch,typed,layout,p,mapped,c,
    safe,events,out,run,settle,free,rfl⟩,frame⟩

end Discv5.Step.RISCV64
