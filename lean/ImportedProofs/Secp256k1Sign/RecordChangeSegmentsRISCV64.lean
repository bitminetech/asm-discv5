import ImportedProofs.Secp256k1Sign.RecordChangeLoaderRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseRISCV64
import ImportedProofs.Secp256k1Sign.RecordEpilogueRISCV64
import ImportedProofs.Secp256k1Sign.RecordTraceRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary ending linear_execution scalar_observations
  wrapperObservations scalarTrace)
open Discv5.Reseed.RISCV64 (step_preserves_permission dataTrace)

set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

theorem ending_path {base : Addr} {s : CPU} {off : Nat}
    {block : List Site} {ops : List Instruction}
    (loaded : CallerCode base s) (start : s.pc = base + BitVec.ofNat 64 off)
    (included : ∀ site ∈ block, site ∈ sites)
    (projected : block.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (aligned : ending off block ops = true)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true) :
    LogicalLocalPath base s block
      (ops.foldl (fun q i => i.step q) s) := by
  induction block generalizing s off ops with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => contradiction
  | cons site rest ih =>
    cases ops with
    | nil => contradiction
    | cons i tail =>
      simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at projected
      simp only [ending, Bool.and_eq_true, beq_iff_eq] at aligned
      have step := loaded.single (included site (by simp)) (aligned.1.1 ▸ start) projected.1
        (Or.inr ⟨i.op.accesses s,rfl,fun a mem => allowed a (List.mem_append_left _ mem)⟩)
      have linearOrLast := Bool.or_eq_true_iff.mp aligned.1.2
      rcases linearOrLast with last | linear
      · have empty : rest = [] := List.isEmpty_iff.mp last
        subst rest
        cases tail with
        | nil => exact .cons step (.nil _)
        | cons => have bad := projected.2; contradiction
      have pc : (i.step s).pc = base + BitVec.ofNat 64 (off + i.bytes) := by
        rw [linear_execution s i linear, start, BitVec.add_assoc, BitVec.ofNat_add]
      have code : CallerCode base (i.step s) := loaded.after step
      have next := ih code pc (fun x h => included x (List.mem_cons_of_mem _ h)) projected.2 aligned.2
        (fun a mem => step_preserves_permission i s a (allowed a (List.mem_append_right _ mem)))
      exact .cons step next

inductive Segment
  | enter | select | endpoint | join | entry | check | increment
  | build | status | emit | done | decrement | restore | exit

def sequenceOps (up : Bool) : List Instruction :=
  [⟨.load .double 5 18 104,4⟩,⟨.addi 5 5 (if up then 1 else -1),2⟩,⟨.store .double 5 18 104,4⟩]

def Segment.description : Segment → Nat × Nat × Nat × List Instruction
  | .enter => (0,0,23,prepare)
  | .select => (60,24,3,selectEvent)
  | .endpoint => (70,27,2,endpointArgs)
  | .join => (80,30,1,[⟨.jump 20,2⟩])
  | .entry => (82,31,5,entryArgs)
  | .check => (100,37,1,[checkStatus false])
  | .increment => (102,38,3,sequenceOps true)
  | .build => (112,41,1,[⟨.add 10 0 18,2⟩])
  | .status => (118,43,1,[checkStatus true])
  | .emit => (120,44,1,[⟨.add 10 0 26,2⟩])
  | .done => (126,46,1,[⟨.jump 26,2⟩])
  | .decrement => (128,47,3,sequenceOps false)
  | .restore => (138,50,3,restoreArgs)
  | .exit => (152,54,15,exitOps)

def Segment.offset (b : Segment) := b.description.1
def Segment.code (b : Segment) := slice b.description.2.1 b.description.2.2.1
def Segment.ops (b : Segment) := b.description.2.2.2

theorem Segment.checked (b : Segment) :
    b.code.map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      b.ops.map (some ∘ ordinary) ∧ b.code.map (·.encoding.width) = b.ops.map (·.bytes) ∧
    ending b.offset b.code b.ops = true := by
  cases b <;> decide +kernel

theorem Segment.path {base : Addr} {s : CPU} (b : Segment) (loaded : CallerCode base s)
    (start : s.pc = base + BitVec.ofNat 64 b.offset)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace b.ops s, a.permitted s.mem = true) :
    LogicalLocalPath base s b.code (applyArgs b.ops s) :=
  ending_path loaded start (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
    b.checked.1 b.checked.2.2 allowed

theorem Segment.observations (b : Segment) (s : CPU) :
    wrapperObservations s b.code = scalarTrace s b.ops :=
  scalar_observations s b.checked.1 b.checked.2.1

theorem sequence_execution (up : Bool) (s : CPU) :
    applyArgs (sequenceOps up) s = RecordBuild.RISCV64.execute (adjust up) s := rfl

end Discv5.RecordChange.RISCV64
