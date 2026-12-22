import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64
import Equal.Discv5OnAddNodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


open LeanRV64D
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory projected_reg)
open Discv5.RecordChange.RISCV64 (projection)

variable {layout : TranslatedMemory} {m out : RegisterMachine}

theorem invoked_memory (mode : Step.RISCV64.LinkLayout) (base : Word)
    (c : Step.Command) (initial : CPU) :
    (Step.RISCV64.invoke mode base c initial).mem = initial.mem := by
  simp only [Step.RISCV64.invoke,Step.RISCV64.entryState,CPU.put]

variable {buf : OnDatagram.Buffers} {size n : Nat} {c : Command}

theorem saved_handler
    (entered : Entered l base buf c size (invoke l base c s))
    (mapped : VirtualState layout m (invoke l base c s))
    (pc : out.regs.get? .PC = some (link m)) (sp : out.regs.get? .x2 = m.regs.get? .x2)
    (regs : ∀ i < 13, savedGpr out i = savedGpr m i)
    (keep : ∀ q, unread P s n q →
      (projection layout out (invoke l base c s)).mem.read8 q = (invoke l base c s).mem.read8 q) :
    HandlerFrame P base c s (projection layout out (invoke l base c s)) n := by
  let start := invoke l base c s
  have same (k : BitVec 5) (eq : readGpr out k = readGpr m k) :
      (projection layout out start).reg k = start.reg k := by
    unfold projection
    rw [projected_reg,eq,mapped.regs.gprs k]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (out.regs.get? .PC).getD 0 = _
    have back := mapped.regs.gprs 1
    change (m.regs.get? .x1).map id = _ at back
    rw [Option.map_id,id_eq] at back
    rw [pc,link,back]
    exact entered.link
  · have eq := same 22 (congrArg (Option.map id) (regs 7 (by decide)))
    simpa [start,invoke,entryState,CPU.reg,CPU.put] using eq
  · have eq := same 23 (congrArg (Option.map id) (regs 8 (by decide)))
    simpa [start,invoke,entryState,CPU.reg,CPU.put] using eq
  · have eq := same 20 (congrArg (Option.map id) (regs 5 (by decide)))
    simpa [start,invoke,entryState,CPU.reg,CPU.put] using eq
  · have eq := same 2 (congrArg (Option.map id) (sp))
    simpa [start,invoke,entryState,CPU.reg,CPU.put] using eq
  · intro j hj
    let q := s.reg 22 + BitVec.ofNat 64 j
    have eq := keep q (.inr ⟨j,hj,rfl⟩)
    rw [invoked_memory] at eq
    exact eq
  · intro q hq
    have eq := keep q (.inl hq)
    rw [invoked_memory] at eq
    exact eq

end Discv5.Step.RISCV64
