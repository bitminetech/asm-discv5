import ImportedProofs.Secp256k1Sign.StepChangeResumeRISCV64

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
open RecordChange.RISCV64

variable {buf : OnDatagram.Buffers} {size n : Nat} {m : RegisterMachine}
open Discv5.RecordBuild.Change (EventData Request)
variable {c : Command}

def ChangeAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (c : Command) (size n : Nat) : Prop :=
  rootPtr (invoke l base c s) = buf.state ∧
  ∀ req : Request, req.extent ≤ size → c.writes = some req.writes →
    EventData (invoke l base c s).mem.read8 (invoke l base c s).mem.read64 ((invoke l base c s).reg 11) req →
    ∃ p : Parameters, p.link = l ∧ p.request = req ∧ p.buffer = buf.actions ∧
      ∃ r : Runtime p.layout p.copy.ordinary, r.entered = m ∧ r.initial = (invoke l base c s) ∧
      Nonempty (StepAccess p r (unread P s n))

def ChangeRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (c : Command) (t : CPU) : Prop :=
  rootPtr (invoke l base c s) = buf.state ∧
  ∃ p : Parameters, p.link = l ∧ c.writes = some p.request.writes ∧ p.buffer = buf.actions ∧
    ∃ a : Invocation p, a.runtime.entered = m ∧ a.cpu = (invoke l base c s) ∧
      ∃ z, Ran a z ∧ Agrees a z ∧ t = returnedState z.last

theorem ChangeAccess.run (g : ChangeAccess P l base buf s m c size n)
    (edge : commandEdge c = .change)
    (entered : Entered l base buf c size (invoke l base c s)) :
    ∃ t, ChangeRun l base buf s m c t ∧ HandlerFrame P base c s t n := by
  obtain ⟨req,_,fit,writes,data⟩ := entered.data.change_data edge
  obtain ⟨p,link,rfl,buffer,r,native,start,⟨h⟩⟩ := g.2 req fit writes data
  rw [← start] at data
  obtain ⟨z,run,ok,frame⟩ := h.resume entered start data
  exact ⟨_,⟨g.1,p,link,writes,buffer,h.invocation data,native,start,z,run,ok,rfl⟩,frame⟩

end Discv5.Step.RISCV64
