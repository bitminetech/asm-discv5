import ImportedProofs.Secp256k1Sign.StepTailFrameX86_64
import Equal.Discv5TimersX86_64

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}

/-- Timer resources at the move and call boundary. -/
structure StepHost (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : Canonical initial
  back : canonical (continuation initial) = true
  context : ∃ d, Transport l (reserve l code) (byteView initial.mem) i.now d
  schedule : Describes l code b i allocated (byteView initial.mem)

variable {mode : Step.X86_64.LinkLayout} {origin : Word} {caller : Cpu}

theorem StepHost.start (h : StepHost l i b allocated code initial)
    (entry : Step.X86_64.TailArgument mode origin false caller initial)
    (scratch : caller.regs.r13 = l.scratch.base) :
    Start l i b allocated code initial := by
  have arg := entry.argument.trans scratch
  exact ⟨h.entry,h.arch,h.sp,arg,h.image,h.envelope,
    h.direction,h.child,h.valid,h.back,h.context,h.schedule⟩

end Discv5.Timers.X86_64
