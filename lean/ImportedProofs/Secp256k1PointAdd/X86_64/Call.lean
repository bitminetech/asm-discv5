import ImportedProofs.Secp256k1PointAdd.X86_64.Geometry

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (savedReg read64_write64)
open Crypto.P256.ModPow.X86_64 (write_one_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

def stageStart (stage : Stage) (offset : Nat) : Nat :=
  offset - ((arguments stage).map Instr.len).sum

def continueAt (base : Val) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (offset + 5)

def ready (stage : Stage) (s : Cpu) : Cpu := execute (arguments stage) s

def callee (stage : Stage) (offset : Nat) (s : Cpu) : Cpu :=
  step (branch stage offset) (ready stage s)

private theorem checked_sites :
    stageSites.all (fun (stage, offset) =>
      (stageStart stage offset + ((arguments stage).map Instr.len).sum == offset) &&
      (offset + 5 ≤ childOffset stage.operation) &&
      decide (decodeAt offset = some (branch stage offset))) = true := by
  decide +kernel

theorem stage_site (stage : Stage) (offset : Nat) (member : (stage, offset) ∈ stageSites) :
    stageStart stage offset + ((arguments stage).map Instr.len).sum = offset ∧
    offset + 5 ≤ childOffset stage.operation ∧
    decodeAt offset = some (branch stage offset) := by
  have h := List.all_eq_true.mp checked_sites (stage, offset) member
  simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using h

structure Called (stage : Stage) (base : Val) (offset : Nat) (s t : Cpu) : Prop where
  pc : t.rip = imageAddress base (.child stage.operation)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  output : t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 stage.result.offset
  left : t.regs.get .rsi = operandPointer s stage.left
  right : t.regs.get .rdx = operandPointer s stage.right
  modulus : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base offset)
  retained : ∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx →
    t.regs.get r = s.regs.get r
  live : t.ms = none

attribute [local irreducible] ready

theorem call_effect (stage : Stage) (offset : Nat) (member : (stage, offset) ∈ stageSites)
    {base : Val} {s : Cpu} (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage offset))
    (prepared : Prepared stage s (ready stage s))
    (target : canonical (imageAddress base (.child stage.operation)) = true) :
    Called stage base offset s (callee stage offset s) := by
  obtain ⟨start, child, _⟩ := stage_site stage offset member
  have next : (ready stage s).rip + 5#64 = continueAt base offset := by
    rw [prepared.pc, pc, continueAt]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, start]
  have address : (ready stage s).rip + 5#64 +
      BitVec.ofNat 64 (childOffset stage.operation - (offset + 5)) =
      imageAddress base (.child stage.operation) := by
    rw [next, continueAt, imageAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [Nat.add_sub_of_le child]
  have sp : (ready stage s).regs.get .rsp - (8 : Val) = s.regs.get .rsp - 8#64 :=
    congrArg (· - (8 : Val)) prepared.stack
  unfold callee branch
  rw [step_call_rel _ prepared.live (by rw [address]; exact target), address, next, sp, prepared.memory]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, prepared.live⟩
  · rw [Regs.get_set_same]
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.output
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.left
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.right
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.modulus
  · intro r sp di si dx cx
    rw [Regs.get_set_ne _ _ _ _ sp.symm]
    exact prepared.retained r di si dx cx

theorem Called.return_word {stage : Stage} {base : Val} {offset : Nat} {s t : Cpu}
    (h : Called stage base offset s t) :
    t.mem.readSize .q (t.regs.get .rsp) = continueAt base offset := by
  rw [h.stack, h.memory]
  exact read64_write64 _ _ _

theorem nested_link (s : Cpu) :
    (⟨s.regs.get .rsp, 8⟩ : Region) = regionSlice (mulStack s) 48 8 := by
  unfold regionSlice mulStack Crypto.P256.ModMul.X86_64.stackRegion savedBase
  congr 1
  exact (BitVec.sub_add_cancel _ _).symm

theorem Called.kept {stage : Stage} {base : Val} {offset : Nat} {s t : Cpu}
    (h : Called stage base offset s t) (valid : (mulStack t).Valid)
    (p : Val) (apart : ¬ (mulStack t).Contains p) :
    t.mem.read p = s.mem.read p := by
  let slot : Region := ⟨t.regs.get .rsp, 8⟩
  have slotValid : slot.Valid := by
    change (⟨t.regs.get .rsp, 8⟩ : Region).Valid
    rw [nested_link]
    exact regionSlice_valid _ _ _ valid (by decide : 48 + 8 ≤ 56)
  have slotApart : ¬ slot.Contains p := by
    change ¬ (⟨t.regs.get .rsp, 8⟩ : Region).Contains p
    rw [nested_link]
    exact fun hit => apart (regionSlice_inside _ 48 8 valid (by decide : 48 + 8 ≤ 56) p hit)
  have kept := write_one_outside s.mem slot slotValid (by decide : 8 ≤ 8)
    (continueAt base offset) p slotApart
  change (s.mem.writeSize .q (t.regs.get .rsp) (continueAt base offset)).read p = _ at kept
  rw [h.stack] at kept
  rwa [h.memory]

private theorem safe_saved (i : Fin 6) :
    savedReg i ≠ .rsp ∧ savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧
      savedReg i ≠ .rdx ∧ savedReg i ≠ .rcx :=
  (by decide +kernel : ∀ j : Fin 6,
    savedReg j ≠ .rsp ∧ savedReg j ≠ .rdi ∧ savedReg j ≠ .rsi ∧
      savedReg j ≠ .rdx ∧ savedReg j ≠ .rcx) i

def stageOut (stage : Stage) (offset : Nat) (s : Cpu) : Cpu :=
  execute (childCode stage.operation) (callee stage offset s)

structure Returned (stage : Stage) (base : Val) (offset : Nat) (s t out : Cpu) : Prop where
  pc : out.rip = continueAt base offset
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : ValueAt out.mem (t.regs.get .rdi) =
    stage.operation.residue (ValueAt t.mem (t.regs.get .rsi)) (ValueAt t.mem (t.regs.get .rdx))
  frame : ∀ p, ¬ (mulStack t).Contains p → ¬ (resultRegion t).Contains p →
    out.mem.read p = s.mem.read p

theorem return_effect {stage : Stage} {base : Val} {offset : Nat} {s : Cpu}
    (called : Called stage base offset s (callee stage offset s))
    (access : FieldAccess (callee stage offset s)) :
    Returned stage base offset s (callee stage offset s) (stageOut stage offset s) := by
  have h : ChildEffect stage.operation (callee stage offset s) (stageOut stage offset s) :=
    child_effect stage.operation _ access
  refine ⟨h.returns.trans called.return_word, h.live, ?_, ?_, h.value, ?_⟩
  · rw [h.stack, called.stack, BitVec.sub_add_cancel]
  · intro i
    obtain ⟨sp, di, si, dx, cx⟩ := safe_saved i
    exact (h.saved i).trans (called.retained _ sp di si dx cx)
  · intro p nest result
    exact (h.frame p nest result).trans (called.kept access.stackValid p nest)

end Discv5.Imported.Secp256k1PointAdd.X86_64
