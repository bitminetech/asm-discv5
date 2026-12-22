import ImportedProofs.Secp256k1Sign.WhoRestoreARM64
import ImportedProofs.Secp256k1Sign.WhoMatchARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordChange.ARM64 (StackSaved)

set_option maxRecDepth 50000
set_option maxHeartbeats 2200000

structure Gate (s : State) (i : Input) (v : State) : Prop where
  pc : v.pc = s.pc + if (waiting i).isSome then 60 else 556
  live : v.status = .Running
  sp : v.sp = s.sp - 96
  saved : StackSaved s v
  work : v.readReg64 (.gpr 28) = i.layout.scratch.base
  slot : ∀ j, waiting i = some j → v.readReg64 .x19 = request i j
  pointer : v.mem.read64 (i.layout.scratch.base + 8) = i.layout.state

variable {l : LinkLayout} {s t v : State} {i : Input} {xs : List RequestFind.ARM64.Access}

theorem Launch.gate (start : Launch l s i)
    (run : Lookup.Ran () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40)
      i (toLookup l s) t xs)
    (check : Decision s.pc i t v)
    : Gate s i v := by
  obtain ⟨_,_,sp,work,_,_,mem,_⟩ := entry_shape l s start.save
  obtain ⟨_,stack,_,keep⟩ := run.abi
  refine ⟨check.next,check.live,check.stack.trans (stack.trans sp),?_,
    check.kept.trans ((keep 28 (by decide)).trans (work.trans start.arg)),?_,?_⟩
  · intro b hb
    rw [check.mem,← mem]
    apply read8_of_cell
    apply run.safe.2.1
    unfold RequestFind.ARM64.stack
    rw [sp]
    simp only [Discv5.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro j w
    have hit := (waiting_iff.mp w).1
    exact (check.slot j hit).trans (pointer_slot hit)
  · rw [check.mem,← start.state]
    apply PacketEncode.read64_agrees
    intro b hb
    apply read8_of_cell
    apply run.safe.2.1
    apply start.find.stackContext
    rw [← run.loan.scratch]
    have fit := start.find.contextValid
    simp [RequestFind.ARM64.contextLoan,RequestFind.ARM64.context,
      Discv5.Baseline.Region.Contains,BitVec.toNat_add]
    omega

theorem Gate.ignore (h : Gate s i v) (skip : waiting i = none)
    (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ b : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * b.val)) 8 = true)
    (l : LinkLayout) :
    let z := runDecoded (block l .exit) v
    v.pc = s.pc + 556 ∧ reference i = [] ∧ RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem := by
  rw [exit_decoded]
  exact ⟨by rw [h.pc,skip]; rfl,ignored skip,
    RecordChange.ARM64.finish_frame h.saved h.sp h.live aligned readable⟩

end Discv5.OnWhoareyou.ARM64
