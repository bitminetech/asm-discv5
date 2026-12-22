import ImportedProofs.Secp256k1Sign.StepQueryData
import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64
import Equal.Discv5LookupStartRISCV64

noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)


/-- Workspace and node state grants for a reachable lookup. -/
structure StepHost (p : Placement) (base : Address) (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Prop where
  entry : SaveEntry p initial base
  arch : l.isa = .riscv64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode base).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  state : StateAt l d (reserve l code) i.free (ramView p initial)
  table : Table l i book (ramView p initial)
  flags : ∀ k, (ramView p initial).read64 ((lookupArea l k).base+32) = i.active k
  cap : d.capacity = i.capacity
  used : d.used = i.used
  linear : Linear p l (reserve l code)
  scratchAligned : l.scratch.base.toNat % 8 = 0
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l) .nextPC (fallPC base 16)) (l.scratch.base+8#64)

variable {buf : OnDatagram.Buffers} {size : Nat} {mode : Step.RISCV64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32}

theorem StepHost.start (h : StepHost p base l i book d code initial)
    {layout : Reseed.RISCV64.TranslatedMemory} {cpu : Crypto.RISCV64.CPU}
    (mapped : Reseed.RISCV64.VirtualState layout initial cpu)
    (mapping : ∀ j < 32, let q := source initial + BitVec.ofNat 64 j
      layout.observed q ∧ p.physical q = layout.backing q)
    (entered : Step.RISCV64.Entered mode origin buf (.lookup target) size cpu)
    (scratch : buf.scratch = l.scratch.base) (typed : i.target = Step.queryId target) :
    Start p base l i book d code initial := by
  obtain ⟨_,_,data⟩ := entered.data.query_data
  have work := entered.work.trans scratch
  have x := mapped.regs.gprs 10
  have y := mapped.regs.gprs 11
  change (initial.regs.get? .x10).map id = _ at x
  change (initial.regs.get? .x11).map id = _ at y
  rw [Option.map_id,id_eq,work] at x
  rw [Option.map_id,id_eq] at y
  have src : source initial = cpu.reg 11 := by rw [source,y]; rfl
  have peer : initial.regs.get? .x11 = some (source initial) := by rw [src,y]
  have identified : Identified (ramView p initial) (source initial) i.target := by
    rw [typed]
    intro j hj
    have obs := mapping j hj
    refine Eq.trans ?_ ((mapped.ram _ obs.1).trans ?_)
    · rw [← obs.2]
      rfl
    · rw [src]
      exact data j hj
  exact ⟨h.entry,
    h.arch,
    h.sp,
    x,
    peer,
    h.image,
    h.envelope,
    h.input,
    ⟨h.state,h.table,identified,h.flags⟩,
    h.cap,
    h.used,
    h.linear,
    h.scratchAligned,
    h.aligned,
    h.region,
    h.read⟩

end Discv5.LookupStart.RISCV64
