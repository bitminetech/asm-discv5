import ImportedProofs.Secp256k1Sign.StepSavedHandlerRISCV64
import ImportedProofs.Secp256k1Sign.StepQueryHostRISCV64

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

open Discv5.Step.RISCV64 (Entered HandlerFrame unread saved_handler)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory projectedMemory projected_read)
attribute [local irreducible] projectedMemory

variable {buf : OnDatagram.Buffers} {size count : Nat} {mode : Step.RISCV64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32} {caller : Crypto.RISCV64.CPU}
  {layout : TranslatedMemory} {c : Driver p (Step.RISCV64.invoke mode origin (.lookup target) caller).pc l i book d code initial}

variable {P : BitVec 64 → Prop}

theorem Boundary.step (h : Boundary c)
    (entered : Entered mode origin buf (.lookup target) size (Step.RISCV64.invoke mode origin (.lookup target) caller))
    (mapped : VirtualState layout initial (Step.RISCV64.invoke mode origin (.lookup target) caller))
    (mapping : ∀ a, unread P caller count a → layout.observed a → layout.backing a = p.physical a)
    (retained : ∀ a, unread P caller count a → code a) :
    ∃ es out, Execution c es out ∧ Settlement c es out ∧ RaceFree c es out ∧
      HandlerFrame P origin (.lookup target) caller (projection layout out (Step.RISCV64.invoke mode origin (.lookup target) caller)) count := by
  obtain ⟨es,out,run⟩ := h.env.complete.1
  have safe := race_free h run
  have ret := (h.env.complete.2 _ _ run).2.1
  refine ⟨es,out,run,settled h run,safe,?_⟩
  refine saved_handler entered mapped ret.pc ret.sp ret.saved ?_
  intro a ha
  let start := (Step.RISCV64.invoke mode origin (.lookup target) caller)
  change (projectedMemory layout out start.mem).read8 a = start.mem.read8 a
  by_cases seen : layout.observed a
  · rw [projected_read seen,← mapped.ram a seen,mapping a ha seen]
    exact safe.text _ (retained a ha)
  · classical
    simp [projectedMemory,Arm64.Memory.read8,seen]

end Discv5.LookupStart.RISCV64
