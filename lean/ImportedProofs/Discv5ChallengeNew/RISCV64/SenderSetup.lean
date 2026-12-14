import ImportedProofs.Discv5ChallengeNew.RISCV64.CopyRun

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Reseed.RISCV64 (run_eager step_keeps_permissions saveLocations)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem Entry.start (entry : Entry layout ordinary p linked s initial) :
    CallerState layout ordinary linked s initial initial s :=
  ⟨entry.native, ⟨fun _ => rfl, fun _ h => h, fun _ _ => rfl⟩,
    fun _ _ => rfl, RAMFrame.refl _ _⟩

theorem StageResources.linear (before : StageResources linked s current)
    (code : List Instruction)
    (kept : ∀ a, InLoans (readLoans linked s) a → (run code current).mem.read8 a = current.mem.read8 a) :
    StageResources linked s (run code current) := by
  have perms (t : CPU) (ops : List Instruction) : SamePermission t (run ops t) := by
    induction ops generalizing t with
    | nil => exact fun _ => rfl
    | cons i rest ih => exact fun a => (step_keeps_permissions i t a).trans (ih (i.step t) a)
  exact ⟨fun a => (before.permits a).trans (perms current code a),
    before.eager.trans (run_eager _ _), fun a h => (kept a h).trans (before.readOnly a h)⟩

theorem Locals.enter {t : CPU} (regs : Locals s t) (linked : LinkedImage) (i : Fin 8) :
    Locals s (enteredState linked i t) := by
  have keep := (entered_arguments linked i t).2.2.1
  rcases regs with ⟨sp, dst, root, temp, ctx⟩
  constructor <;> rw [keep _ (by decide) (by decide)] <;> assumption

theorem spill_loan (entry : Entry layout ordinary p linked s initial) {x : Reg × Nat}
    (member : x ∈ saveLocations) (i : Fin 8) :
    (saveStack s).Contains (frame s + BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_contains_offset _ (stack_geometry entry.stackDepth entry.stackAligned).2.1
  have bound := (save_locations_fit x member).1
  change x.2 + i.val < 112
  omega

theorem spill_preserves (entry : Entry layout ordinary p linked s initial)
    {a : Addr} (loan : InLoans (readLoans linked s) a) :
    (savedMemory s).read8 a = s.mem.read8 a := by
  apply saved_outside
  intro x member i eq
  have cell := (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 _ (spill_loan entry member i)
  exact entry.separated a ⟨wholeStack s, by simp [writeLoans], eq.symm ▸ cell⟩ loan

def enterSender (linked : LinkedImage) (s : CPU) :=
  enteredState linked 0 (execBlock prologueBlock s)

theorem sender_setup (entry : Entry layout ordinary p linked s initial)
    (aligned : (s.reg 10).toNat % 8 = 0) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start initial (setupCode prologueBlock 0) child ∧
      CallerState layout ordinary linked s initial child (enterSender linked s) ∧
      Locals s (enterSender linked s) ∧ CopyArgs linked s (enterSender linked s) .sender ∧
      (enterSender linked s).mem = savedMemory s ∧ NativeEffects initial child := by
  obtain ⟨path, pc, _, _⟩ := prologue_replay entry aligned
  obtain ⟨sp, dst, ptr, src, width, root, temp, ctx, mem⟩ := prologue_effect s
  have rootRead : (savedMemory s).read64 (s.reg 10 + 8#64) = cpuRoot s := by
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro i
    apply spill_preserves entry
    exact loanAt (r := rootLoan s) (by simp [readLoans, dataLoans])
      (entry.inputFits _ (by simp [dataLoans])) i.isLt
  have resources : StageResources linked s (execBlock prologueBlock s) := by
    rw [execBlock, prologue_instructions]
    apply entry.start.resources.linear
    intro a h
    rw [mem]
    exact spill_preserves entry h
  obtain ⟨child, run, after, effects⟩ := entry.start.setupAt entry prologueBlock 0 path resources pc plan start
  have locals : Locals s (execBlock prologueBlock s) := by
    rw [execBlock, prologue_instructions]
    exact ⟨sp, dst, root.trans rootRead, temp, ctx⟩
  obtain ⟨ip, back, keep, memory⟩ := entered_arguments linked 0 (execBlock prologueBlock s)
  have live := locals.enter linked 0
  refine ⟨_, run, after, live, ⟨ip, back, live.sp, ?_, ?_, ?_⟩, memory.trans ?_, effects⟩
  · unfold enterSender
    rw [keep _ (by decide) (by decide), execBlock, prologue_instructions, ptr]
    exact (BitVec.add_zero _).symm
  · unfold enterSender
    rw [keep _ (by decide) (by decide), execBlock, prologue_instructions, src]
    rfl
  · unfold enterSender
    rw [keep _ (by decide) (by decide), execBlock, prologue_instructions, width]
    rfl
  · rw [execBlock, prologue_instructions, mem]

end Discv5.ChallengeNew.RISCV64
