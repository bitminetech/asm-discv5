import Proofs.Discv5ENRTextDecodeRISCV64Fetch

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .STORE (imm, src, rs, width) => execute_STORE imm src rs width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .MUL (rs2, rs1, dst, sign) => execute_MUL rs2 rs1 dst sign
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def retireFetched : SailM Bool := do
  match ← fetch () with
  | .F_RVC word => retireDecoded 2 (← encdec_compressed_backwards word)
  | .F_Base word => retireDecoded 4 (← encdec_backwards word)
  | _ => pure false

theorem executes_expansion {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  have scalar := scalar_at member
  cases raw : site.encoding with
  | compressed =>
    rw [raw] at scalar
    simp [executeLeaf,scalar]
  | base =>
    rw [raw] at scalar
    have ordinary : ∀ other ∈ sites, (∃ word, other.encoding = .base word) → expand other.instr = none := by
      intro other belongs
      simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [expand]
    rw [executeLeaf, ordinary site member ⟨_,raw⟩, scalar]

theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, executes_expansion member, execute,
    run_tick after next atNext, run_pure]

theorem fetched_instruction {layout : Placement} {before : Machine} {base : Address} {site : Site}
    (entry : FetchBoundary layout before base) (members : site ∈ sites)
    (loaded : CodeLoaded layout base before)
    (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (multiply : (currentlyEnabled .Ext_M).run before = .ok true before)
    (zmmul : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run before = .ok enabled before)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before) :
    retireFetched.run before = (retireDecoded site.encoding.width site.instr).run before := by
  have fetched := actual_fetch entry members loaded pc
  have decoded := decoded_with_extensions before entry.compressed multiply zmmul landingPads members
  rw [retireFetched,run_bind,fetched]
  cases encoding : site.encoding <;> rw [encoding] at decoded <;>
    simp only [Encoding.fetchResult, Encoding.decode, Encoding.width, run_bind] at decoded ⊢ <;>
    rw [decoded]

/-- Every selected primitive is the instruction arm of the pinned Sail executor. -/
theorem pinned_scalar {site : Site} (member : site ∈ sites) :
    LeanRV64D.Functions.execute site.scalar = executeScalar site.scalar := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pinned_decoder_dispatch {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .compressed _ => LeanRV64D.Functions.execute site.instr = pure (.ExecuteAs site.scalar)
    | .base _ => LeanRV64D.Functions.execute site.instr = executeScalar site.scalar := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def sailExecute (instr : instruction) : SailM ExecutionResult := do
  match ← LeanRV64D.Functions.execute instr with
  | .ExecuteAs scalar => LeanRV64D.Functions.execute scalar
  | final => pure final

theorem sail_executor_success {site : Site} (member : site ∈ sites) {s t : Machine}
    (execution : (executeScalar site.scalar).run s = .ok (.Retire_Success ()) t) :
    (sailExecute site.instr).run s = .ok (.Retire_Success ()) t := by
  have pinned := pinned_decoder_dispatch member
  unfold sailExecute
  rw [run_bind]
  cases enc : site.encoding with
  | compressed =>
    rw [enc] at pinned
    change LeanRV64D.Functions.execute site.instr = pure (.ExecuteAs site.scalar) at pinned
    rw [pinned,run_pure]
    simp only [pinned_scalar member,execution]
  | base =>
    rw [enc] at pinned
    change LeanRV64D.Functions.execute site.instr = executeScalar site.scalar at pinned
    rw [pinned,execution]
    rfl

end Discv5.ENRTextDecode.RISCV64
