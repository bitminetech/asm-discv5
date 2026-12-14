import ImportedProofs.Discv5ChallengeNew.RISCV64.LocalPath
import ImportedProofs.Discv5RandomRISCV64.Linear

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (fetchGranules sequential step_sequential step_preserves_permission)
open Discv5.Random.RISCV64 (linearSpans serialOp projectedInstruction)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def prologueBlock : List Site := sites.take 21
def endpointBlock : List Site := (sites.drop 22).take 3
def clockBlock : List Site := (sites.drop 26).take 6
def protocolDestinationBlock : List Site := (sites.drop 33).take 1
def protocolSourceBlock : List Site := (sites.drop 35).take 2
def nonceBlock : List Site := (sites.drop 38).take 8
def idNonceBlock : List Site := (sites.drop 47).take 7
def findBlock : List Site := (sites.drop 55).take 2
def sequenceBlock : List Site := (sites.drop 60).take 3
def restoreBlock : List Site := (sites.drop 64).take 14

theorem block_spans :
    linearSpans 0 prologueBlock 50 ∧ linearSpans 54 endpointBlock 66 ∧
    linearSpans 70 clockBlock 88 ∧ linearSpans 92 protocolDestinationBlock 96 ∧
    linearSpans 100 protocolSourceBlock 106 ∧ linearSpans 110 nonceBlock 134 ∧
    linearSpans 138 idNonceBlock 158 ∧ linearSpans 162 findBlock 168 ∧
    linearSpans 176 sequenceBlock 184 ∧ linearSpans 188 restoreBlock 216 := by
  decide +kernel

theorem member_slice {s : Site} {start extent : Nat}
    (seen : s ∈ (sites.drop start).take extent) : s ∈ sites :=
  List.mem_of_mem_drop (List.mem_of_mem_take seen)

def execBlock (block : List Site) (s : CPU) : CPU :=
  run (block.filterMap projectedInstruction) s

def fetchData (block : List Site) (s : CPU) : List Access :=
  match block with
  | [] => []
  | site :: rest => match projectedInstruction site with
    | none => []
    | some i => fetchGranules s.pc i.bytes ++ i.op.accesses s ++ fetchData rest (i.step s)

theorem image_after_step {base : Addr} (i : Instruction) (s : CPU)
    (loaded : WrapperLoaded base s.mem) (executable : s.mem.canExec base 220 = true)
    (authority : ∀ a ∈ i.op.accesses s, a.permitted s.mem = true) :
    WrapperLoaded base (i.step s).mem := by
  intro j within
  have span : j < 220 := by rw [image_length] at within; omega
  have cell := (allPerm_true_iff s.mem (·.x) _ _).mp executable j span
  rcases i with ⟨op, width⟩
  cases op
  case store w src r off =>
    have allowed := authority (.write (s.reg r + off) w) (by simp [Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at allowed
    exact (Discv5.Reseed.RISCV64.store_preserves_executable cell allowed.2 (s.reg src)).trans (loaded j within)
  case branch => simp only [Instruction.step]; split <;> exact loaded j within
  all_goals exact loaded j within

theorem linear_replay {base : Addr} {s : CPU} {start finish : Nat} {block : List Site}
    (order : linearSpans start block finish) (member : ∀ site ∈ block, site ∈ sites)
    (fit : base.toNat + 220 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 start) (loaded : WrapperLoaded base s.mem)
    (executable : s.mem.canExec base 220 = true)
    (access : ∀ a ∈ dataTrace (block.filterMap projectedInstruction) s, a.permitted s.mem = true) :
    let out := execBlock block s
    LocalPath base s (block.map (·.instr)) (fetchData block s) out ∧
      out.pc = base + BitVec.ofNat 64 finish ∧
      WrapperLoaded base out.mem ∧ out.mem.canExec base 220 = true := by
  induction block generalizing s start with
  | nil =>
    unfold linearSpans at order
    subst finish
    exact ⟨.done, pc, loaded, executable⟩
  | cons site rest ih =>
    obtain ⟨offset, serial, next⟩ := order
    have witness : ∃ op, scalarOp site.instr = some op := by
      unfold serialOp at serial
      cases observed : scalarOp site.instr with
      | none => simp [observed] at serial
      | some op => exact ⟨op, rfl⟩
    obtain ⟨op, projected⟩ := witness
    let i : Instruction := ⟨op, site.encoding.width⟩
    have form : projectedInstruction site = some i := by simp [projectedInstruction, projected, i]
    have checked : validOperands op = true ∧ sequential op = true := by
      simpa [serialOp, projected] using serial
    have position : s.pc = base + BitVec.ofNat 64 site.offset := by rw [offset, pc]
    have atSite := LocalSite.of_loaded (member site List.mem_cons_self) position fit alignment loaded executable
    rw [List.filterMap_cons, form, dataTrace] at access
    have here : ∀ a ∈ op.accesses s, a.permitted s.mem = true :=
      fun a used => access a (List.mem_append_left _ used)
    have later : ∀ a ∈ dataTrace (rest.filterMap projectedInstruction) (i.step s),
        a.permitted (i.step s).mem = true :=
      fun a used => step_preserves_permission i s a (access a (List.mem_append_right _ used))
    have outPC : (i.step s).pc = base + BitVec.ofNat 64 (start + site.encoding.width) := by
      rw [step_sequential _ _ checked.2, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨path, finish, finalLoaded, finalExec⟩ := ih next
      (fun a inside => member a (List.mem_cons_of_mem _ inside)) outPC
      (image_after_step i s loaded executable here) ((permitted_step_exec i s _ _).trans executable)
      later
    simp only [execBlock, List.filterMap_cons, form, run, List.map_cons, fetchData]
    exact ⟨.scalar atSite projected checked.1 here path, finish, finalLoaded, finalExec⟩

end Discv5.ChallengeNew.RISCV64
