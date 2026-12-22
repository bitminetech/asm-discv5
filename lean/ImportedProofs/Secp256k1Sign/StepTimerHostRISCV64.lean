import ImportedProofs.Secp256k1Sign.StepTailFrameRISCV64
import Equal.Discv5TimersRISCV64

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

/-- Timer resources at the move and call boundary. -/
structure StepHost (p : Placement) (base : Word) (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  linear : Linear p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  context : ∃ d, Transport l (reserve l code) (ramView p initial) i.now d
  schedule : Describes l code b i allocated (ramView p initial)

variable {mode : Step.RISCV64.LinkLayout} {origin : Word} {caller : CPU}
open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)

theorem StepHost.start (h : StepHost p base l i b allocated code initial)
    {layout : TranslatedMemory} {cpu : CPU} (mapped : VirtualState layout initial cpu)
    (entry : Step.RISCV64.TailArgument mode origin false caller cpu)
    (scratch : caller.reg 20 = l.scratch.base) :
    Start p base l i b allocated code initial := by
  have arg := mapped.regs.gprs 10
  change (initial.regs.get? .x10).map id = _ at arg
  rw [Option.map_id,id_eq,entry.argument,scratch] at arg
  exact ⟨h.entry,h.arch,h.sp,arg,h.image,h.envelope,
    h.linear,h.scratchAligned,h.aligned,h.region,h.context,h.schedule⟩

end Discv5.Timers.RISCV64
