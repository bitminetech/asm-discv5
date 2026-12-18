import Proofs.Discv5DeriveKeysRISCV64Installed

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

def straight : Op → Bool
  | .branch .. | .jump .. | .ret => false
  | _ => true

theorem linear_pc (i : Instruction) (s : CPU) (h : straight i.op = true) :
    (i.step s).pc = s.pc + BitVec.ofNat 64 i.bytes := by
  rcases i with ⟨op, n⟩
  cases op <;> first | rfl | contradiction

def accepts : Nat → List Site → List Instruction → Bool
  | _, [], [] => true
  | off, site :: tail, i :: ops =>
    (site.offset == off) && validOperands i.op && (tail.isEmpty || straight i.op) &&
      accepts (off + i.bytes) tail ops
  | _, _, _ => false

structure Block (layout : LinkLayout) (off : Nat) (block : List Site) (ops : List Instruction) : Prop where
  included : ∀ site ∈ block, site ∈ sites layout
  projected : block.map projectSite = ops.map some
  accepted : accepts off block ops = true

def Allowed (s : CPU) (ops : List Instruction) : Prop :=
  ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true

def runOps (ops : List Instruction) (s : CPU) := ops.foldl (fun state op => op.step state) s

variable {off : Nat} {block : List Site} {ops : List Instruction}

private theorem project {site : Site} {i : Instruction} (eq : projectSite site = some i) :
    scalarOp site.instr = some i.op ∧ site.encoding.width = i.bytes := by
  unfold projectSite at eq
  obtain ⟨op, found, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨found, rfl⟩

theorem Block.path (h : Block layout off block ops)
    (text : Installed layout base s.mem) (pc : s.pc = base + BitVec.ofNat 64 off)
    (allowed : Allowed s ops) : LogicalLocalPath layout base s block (runOps ops s) := by
  induction block generalizing s off ops with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => have := h.projected; contradiction
  | cons site tail ih =>
    obtain ⟨included, projection, check⟩ := h
    cases ops with
    | nil => contradiction
    | cons i ops =>
      simp only [List.map_cons, List.cons.injEq] at projection
      simp only [accepts, Bool.and_eq_true, beq_iff_eq] at check
      obtain ⟨⟨⟨address, valid⟩, linear⟩, rest⟩ := check
      obtain ⟨found, width⟩ := project projection.1
      have inside := included site List.mem_cons_self
      have here : s.pc = base + BitVec.ofNat 64 site.offset := by rw [address, pc]
      obtain ⟨even, exec, bits⟩ := text.atSite inside here
      have permit : ∀ a ∈ i.op.accesses s, a.permitted s.mem = true :=
        fun a hit => allowed a (List.mem_append_left _ hit)
      have localStep : VirtualLocalAt layout base s site i.op :=
        ⟨inside, here, found, even, exec, bits, valid, permit⟩
      refine .cons localStep ?_
      rw [width]
      change LogicalLocalPath layout base (i.step s) tail (runOps ops (i.step s))
      cases tail with
      | nil =>
        cases ops with
        | nil => exact .nil _
        | cons => have := projection.2; contradiction
      | cons j js =>
        refine ih ⟨fun x hit => included x (List.mem_cons_of_mem _ hit), projection.2, rest⟩
          (text.after i permit) ?_ ?_
        · rw [linear_pc _ _ (by simpa using linear), pc, BitVec.add_assoc, BitVec.ofNat_add]
        · intro a hit
          exact step_preserves_permission i s a (allowed a (List.mem_append_right _ hit))

end Discv5.DeriveKeys.RISCV64
