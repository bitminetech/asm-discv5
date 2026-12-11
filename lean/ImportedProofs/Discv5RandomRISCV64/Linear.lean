import ImportedProofs.Discv5RandomRISCV64.VirtualLocal

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (sequential step_sequential)

set_option maxHeartbeats 18000000
set_option maxRecDepth 1000000

def serialOp (site : Site) : Bool :=
  (scalarOp site.instr).any (fun op => validOperands op && sequential op)

def linearSpans : Nat → List Site → Nat → Prop
  | start, [], finish => start = finish
  | start, site :: tail, finish =>
    site.offset = start ∧ serialOp site = true ∧ linearSpans (start + site.encoding.width) tail finish

instance (start : Nat) (block : List Site) (finish : Nat) : Decidable (linearSpans start block finish) := by
  induction block generalizing start with
  | nil => exact inferInstanceAs (Decidable (start = finish))
  | cons site tail ih =>
    letI : Decidable (linearSpans (start + site.encoding.width) tail finish) := ih _
    exact inferInstanceAs (Decidable
      (site.offset = start ∧ serialOp site = true ∧ linearSpans (start + site.encoding.width) tail finish))

def entryBlock (linked : LinkedImage) : List Site := (sites linked).take 17

def prepareBlock (linked : LinkedImage) : List Site := ((sites linked).drop 18).take 20

def copyArgumentsBlock (linked : LinkedImage) : List Site := ((sites linked).drop 43).take 2

def restoreBlock (linked : LinkedImage) : List Site := ((sites linked).drop 48).take 14

theorem linear_spans (linked : LinkedImage) :
    linearSpans 0 (entryBlock linked) 34 ∧
    linearSpans 38 (prepareBlock linked) 94 ∧
    linearSpans 112 (copyArgumentsBlock linked) 116 ∧
    linearSpans 124 (restoreBlock linked) 152 := by
  cases linked <;> decide +kernel

def projectedInstruction (site : Site) : Option Instruction :=
  (scalarOp site.instr).map (fun op => ⟨op, site.encoding.width⟩)

inductive LinearMemory (linked : LinkedImage) (base : Addr) : CPU → List Site → Prop where
  | nil (s) : LinearMemory linked base s []
  | cons {s site tail op}
      (projection : scalarOp site.instr = some op)
      (loaded : WrapperLoaded linked base s.mem)
      (executable : s.mem.canExec base 156 = true)
      (permitted : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
      (rest : LinearMemory linked base ((⟨op, site.encoding.width⟩ : Instruction).step s) tail) :
    LinearMemory linked base s (site :: tail)

theorem LinearMemory.replay {linked : LinkedImage} {base : Addr} {s : CPU}
    {start finish : Nat} {block : List Site}
    (memory : LinearMemory linked base s block)
    (order : linearSpans start block finish)
    (member : ∀ site ∈ block, site ∈ sites linked)
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 start) :
    let out := run (block.filterMap projectedInstruction) s
    LogicalLocalPath linked base s block out ∧ out.pc = base + BitVec.ofNat 64 finish := by
  induction memory generalizing start with
  | nil s =>
    unfold linearSpans at order
    subst finish
    exact ⟨.nil _,pc⟩
  | @cons s site tail op projection loaded executable perms rest ih =>
    obtain ⟨offset, straight, following⟩ := order
    unfold serialOp at straight
    rw [projection] at straight
    have checked : validOperands op = true ∧ sequential op = true := by simpa using straight
    have atSite : s.pc = base + BitVec.ofNat 64 site.offset := by rw [offset, pc]
    have inImage := member site List.mem_cons_self
    have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
      rw [atSite, fetchWord inImage loaded]
      cases site.encoding <;> rfl
    obtain ⟨even,canExec⟩ := localFetchPermissions inImage atSite fit alignment loaded executable
    have nextPos : ((⟨op, site.encoding.width⟩ : Instruction).step s).pc =
        base + BitVec.ofNat 64 (start + site.encoding.width) := by
      rw [step_sequential _ _ checked.2, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨remainder,done⟩ := ih following (fun a inside => member a (List.mem_cons_of_mem _ inside)) nextPos
    simp only [List.filterMap_cons, projectedInstruction, projection, Option.map_some, run]
    exact ⟨.cons ⟨inImage, atSite, projection, even, canExec, bits, checked.1, perms⟩ remainder,done⟩

theorem no_local_image_write {which : LinkedImage} {base : Addr}
    (i : Instruction) (s : CPU)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base 156 = true)
    (authority : ∀ a ∈ i.op.accesses s, a.permitted s.mem = true) :
    WrapperLoaded which base (i.step s).mem := by
  intro j within
  have span : j < 156 := by rw [image_length] at within; omega
  have cell := (allPerm_true_iff s.mem (·.x) _ _).mp executable j span
  rcases i with ⟨op, width⟩
  cases op
  case store w src r off =>
    have allowed := authority (.write (s.reg r + off) w) (by simp [Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at allowed
    have write := allowed.2
    exact (Discv5.Reseed.RISCV64.store_preserves_executable cell write (s.reg src)).trans (loaded j within)
  case branch => simp only [Instruction.step]; split <;> exact loaded j within
  all_goals exact loaded j within

theorem LinearMemory.of_trace {which : LinkedImage} {base : Addr} {s : CPU}
    {start finish : Nat} {block : List Site}
    (order : linearSpans start block finish)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base 156 = true)
    (allowed : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (block.filterMap projectedInstruction) s,
      a.permitted s.mem = true) : LinearMemory which base s block := by
  induction block generalizing s start with
  | nil => exact .nil s
  | cons site tail ih =>
    obtain ⟨_, valid, next⟩ := order
    have witness : ∃ op, scalarOp site.instr = some op := by
      unfold serialOp at valid
      cases observed : scalarOp site.instr with
      | none => simp [observed] at valid
      | some op => exact ⟨op,rfl⟩
    obtain ⟨op,projected⟩ := witness
    let i : Instruction := ⟨op, site.encoding.width⟩
    have effects : (site :: tail).filterMap projectedInstruction = i :: tail.filterMap projectedInstruction := by
      simp [projectedInstruction, projected, i]
    rw [effects, Discv5.Reseed.RISCV64.dataTrace] at allowed
    have here : ∀ a ∈ op.accesses s, a.permitted s.mem = true :=
      fun a member => allowed a (List.mem_append_left _ member)
    have there : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (tail.filterMap projectedInstruction) (i.step s),
        a.permitted (i.step s).mem = true := by
      intro a member
      exact Discv5.Reseed.RISCV64.step_preserves_permission i s a (allowed a (List.mem_append_right _ member))
    refine .cons projected loaded executable here (ih next ?_ ?_ there)
    · exact no_local_image_write i s loaded executable here
    · exact (permitted_step_exec i s _ _).trans executable


end Discv5.Random.RISCV64
