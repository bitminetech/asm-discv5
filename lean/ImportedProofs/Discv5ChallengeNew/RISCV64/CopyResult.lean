import ImportedProofs.Discv5ChallengeNew.RISCV64.CopyAdmission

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

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Reseed.RISCV64 (projection_eager)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
variable {field : Field}

structure Locals (s t : CPU) : Prop where
  sp : t.reg 2 = frame s
  dst : t.reg 9 = s.reg 11
  root : t.reg 19 = cpuRoot s
  temp : t.reg 20 = s.reg 10 + 136#64
  ctx : t.reg 26 = s.reg 10

theorem copy_continues (entry : Entry layout ordinary p linked s initial) :
    ∀ site ∈ Discv5.Copy.RISCV64.sites,
      fieldBase linked + BitVec.ofNat 64 site.offset ≠ s.reg 1 := by
  have offsets : (Discv5.Copy.RISCV64.sites.map (·.offset)).all (· < 20) = true := by decide +kernel
  intro site member back
  have bound := List.all_eq_true.mp offsets _ (List.mem_map_of_mem member)
  apply entry.returnOutside
  rw [← back]
  exact loanAt (r := codeRegion (fieldBase linked)) (by simp [codeLoans, fieldBase])
    (copy_layout linked .sender).1 (i := site.offset) (of_decide_eq_true bound)

theorem copy_locals {out : RegisterMachine} (state : VirtualState layout m current)
    (before : Locals s current) (kept : Discv5.Copy.RISCV64.Kept m out) :
    Locals s (copyResult layout current out) := by
  rcases before with ⟨sp, dst, root, temp, ctx⟩
  constructor
  · apply Eq.trans _ sp
    have src := state.regs.gprs 2
    change (m.regs.get? .x2).map id = some (current.reg 2#5) at src
    unfold copyResult
    rw [Discv5.Reseed.RISCV64.projected_reg]
    change ((out.regs.get? .x2).map id).getD 0 = _
    rw [kept.protectedRegisters .x2 rfl, src]
    rfl
  · apply Eq.trans _ dst
    have src := state.regs.gprs 9
    change (m.regs.get? .x9).map id = some (current.reg 9#5) at src
    unfold copyResult
    rw [Discv5.Reseed.RISCV64.projected_reg]
    change ((out.regs.get? .x9).map id).getD 0 = _
    rw [kept.protectedRegisters .x9 rfl, src]
    rfl
  · apply Eq.trans _ root
    have src := state.regs.gprs 19
    change (m.regs.get? .x19).map id = some (current.reg 19#5) at src
    unfold copyResult
    rw [Discv5.Reseed.RISCV64.projected_reg]
    change ((out.regs.get? .x19).map id).getD 0 = _
    rw [kept.protectedRegisters .x19 rfl, src]
    rfl
  · apply Eq.trans _ temp
    have src := state.regs.gprs 20
    change (m.regs.get? .x20).map id = some (current.reg 20#5) at src
    unfold copyResult
    rw [Discv5.Reseed.RISCV64.projected_reg]
    change ((out.regs.get? .x20).map id).getD 0 = _
    rw [kept.protectedRegisters .x20 rfl, src]
    rfl
  · apply Eq.trans _ ctx
    have src := state.regs.gprs 26
    change (m.regs.get? .x26).map id = some (current.reg 26#5) at src
    unfold copyResult
    rw [Discv5.Reseed.RISCV64.projected_reg]
    change ((out.regs.get? .x26).map id).getD 0 = _
    rw [kept.protectedRegisters .x26 rfl, src]
    rfl

structure FieldResult (linked : LinkedImage) (s current t : CPU) (field : Field) : Prop where
  pc : t.pc = resumePC linked field.index
  cursor : t.reg 10 = s.reg 11 + BitVec.ofNat 64 (field.offset + field.width)
  locals : Locals s t
  bytes : ∀ i < field.width, t.mem.read8 (s.reg 11 + BitVec.ofNat 64 (field.offset + i)) =
    s.mem.read8 ((field.source linked s).base + BitVec.ofNat 64 i)
  kept : ∀ a, ¬ (field.target s).Contains a → t.mem.read8 a = current.mem.read8 a
  resources : StageResources linked s t

theorem field_result {last : RegisterMachine}
    (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (locals : Locals s current) (args : CopyArgs linked s current field)
    (effects : CopyEffect current (copyResult layout current last))
    (kept : Discv5.Copy.RISCV64.Kept m last) :
    FieldResult linked s current (copyResult layout current last) field := by
  obtain ⟨pc, cursor, bytes, other, _⟩ := effects
  rw [args.dst, args.size] at cursor other
  rw [args.dst, args.size, args.src] at bytes
  obtain ⟨valid, inside⟩ := field.region entry.slotFits
  have unchanged (a : Addr) (outside : ¬ (field.target s).Contains a) :
      (copyResult layout current last).mem.read8 a = current.mem.read8 a := by
    apply other
    intro i hi hit
    exact outside (hit.symm ▸ region_contains_offset _ valid i hi)
  refine ⟨pc.trans args.link, ?_, copy_locals before.native locals kept, ?_, unchanged,
    ⟨fun a => (before.resources.permits a).trans (afterLookup_permissions a),
      before.resources.eager.trans (projection_eager _ _ _), ?_⟩⟩
  · rw [cursor, Field.target, BitVec.add_assoc, BitVec.ofNat_add]
  · intro i hi
    have copied := bytes i hi
    rw [Field.target, BitVec.add_assoc, ← BitVec.ofNat_add] at copied
    apply copied.trans
    apply before.resources.readOnly
    apply field.read
    exact region_contains_offset _ (entry.inputFits _ (field.member linked s).1) i
      ((field.member linked s).2.symm ▸ hi)
  · intro a loan
    apply Eq.trans _ (before.resources.readOnly _ loan)
    exact unchanged a (fun written =>
      entry.separated a ⟨slot s, by simp [writeLoans], inside a written⟩ loan)

end Discv5.ChallengeNew.RISCV64
