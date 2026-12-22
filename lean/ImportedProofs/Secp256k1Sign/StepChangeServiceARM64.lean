import ImportedProofs.Secp256k1Sign.StepChangeResumeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open RecordChange.ARM64

variable {buf : OnDatagram.Buffers} {size n : Nat}
open Discv5.RecordBuild.Change (EventData Request)
variable {c : Command}

def ChangeAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (c : Command) (size n : Nat) : Prop :=
  rootPtr (invoke l base c s) = buf.state ∧
  ∀ req : Request, req.extent ≤ size → c.writes = some req.writes →
    EventData (invoke l base c s).mem.read8 (invoke l base c s).mem.read64 ((invoke l base c s).readReg64 .x1) req →
    ∃ p : Parameters, p.link = l ∧ p.request = req ∧ p.buffer = buf.actions ∧
      Nonempty (StepAccess p (invoke l base c s) (unread P s n))

def ChangeRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (c : Command) (t : State) : Prop :=
  rootPtr (invoke l base c s) = buf.state ∧
  ∃ p : Parameters, p.link = l ∧ c.writes = some p.request.writes ∧ p.buffer = buf.actions ∧
    ∃ a : Invocation p, a.cpu = (invoke l base c s) ∧
      ∃ z, Ran a z ∧ Agrees a z ∧ t = returnedState z.last

theorem ChangeAccess.run (g : ChangeAccess P l base buf s c size n)
    (edge : commandEdge c = .change)
    (entered : Entered l base buf c size (invoke l base c s)) :
    ∃ t, ChangeRun l base buf s c t ∧ HandlerFrame P base c s t n := by
  obtain ⟨req,_,fit,writes,data⟩ := entered.data.change_data edge
  obtain ⟨p,link,rfl,buffer,⟨h⟩⟩ := g.2 req fit writes data
  obtain ⟨z,run,ok,frame⟩ := h.resume entered data
  exact ⟨_,⟨g.1,p,link,writes,buffer,h.invocation data,rfl,z,run,ok,rfl⟩,frame⟩

end Discv5.Step.ARM64
