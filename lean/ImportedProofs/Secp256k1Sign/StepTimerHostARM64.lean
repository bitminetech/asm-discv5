import ImportedProofs.Secp256k1Sign.StepTailFrameARM64
import Equal.Discv5TimersARM64

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

/-- Timer resources at the move and call boundary. -/
structure StepHost (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  context : ∃ d, Transport l (reserve l code) initial.mem i.now d
  schedule : Describes l code b i allocated initial.mem

variable {mode : Step.ARM64.LinkLayout} {origin : Word} {caller : State}

theorem StepHost.start (h : StepHost l i b allocated code initial)
    (entry : Step.ARM64.TailArgument mode origin false caller initial)
    (scratch : caller.readReg64 (.gpr 22) = l.scratch.base) :
    Start l i b allocated code initial := by
  have arg := entry.argument.trans scratch
  exact ⟨h.entry,h.arch,h.sp,arg,h.image,h.envelope,
    h.context,h.schedule⟩

end Discv5.Timers.ARM64
