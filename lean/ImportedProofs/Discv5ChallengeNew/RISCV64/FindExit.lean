import ImportedProofs.Discv5ChallengeNew.RISCV64.FindAdmission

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

open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory projected_reg projected_read
  SamePermission projected_permissions_rwx projection_eager)

noncomputable def afterLookup (layout : TranslatedMemory) (out : RegisterMachine) (current : CPU) : CPU :=
  projectedCPU out (projectedMemory layout out current.mem)

theorem afterLookup_view {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU}
    {resume : Addr} (pc : out.regs.get? .PC = some resume) (present : Populated out) :
    VirtualState layout out (afterLookup layout out current) := by
  refine ⟨⟨?_, ?_⟩, fun _ h => (projected_read h).symm⟩
  · change out.regs.get? .PC = some ((out.regs.get? .PC).getD 0)
    rw [pc]
    rfl
  · intro r
    rw [show (afterLookup layout out current).reg r = (readGpr out r).getD 0 from
      projected_reg out _ r]
    have live := present r
    cases eq : readGpr out r with
    | none => simp [eq] at live
    | some _ => rfl

theorem afterLookup_pc {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU}
    {resume : Addr} (pc : out.regs.get? .PC = some resume) :
    (afterLookup layout out current).pc = resume := by
  change (out.regs.get? .PC).getD 0 = _
  rw [pc]
  rfl

theorem afterLookup_stack {layout : TranslatedMemory} {child out : RegisterMachine}
    {current incoming : CPU} (view : VirtualState layout child incoming)
    (stack : out.regs.get? .x2 = child.regs.get? .x2)
    (same : incoming.reg 2#5 = current.reg 2#5) :
    (afterLookup layout out current).reg 2#5 = current.reg 2#5 := by
  have read := view.regs.gprs 2
  change (child.regs.get? .x2).map id = _ at read
  rw [Option.map_id] at read
  rw [show (afterLookup layout out current).reg 2#5 = (readGpr out 2#5).getD 0 from
    projected_reg out _ _]
  change ((out.regs.get? .x2).map id).getD 0 = _
  rw [Option.map_id, stack, read]
  exact same

theorem afterLookup_permissions {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU} :
    SamePermission current (afterLookup layout out current) :=
  fun a => (projected_permissions_rwx layout out current.mem a).symm

theorem afterLookup_preserves {layout : TranslatedMemory} {before out : RegisterMachine} {current : CPU}
    (view : VirtualState layout before current) {a : Addr}
    (keep : out.mem[(layout.backing a).toNat]? = before.mem[(layout.backing a).toNat]?) :
    (afterLookup layout out current).mem.read8 a = current.mem.read8 a := by
  classical
  by_cases h : layout.observed a
  · rw [show (afterLookup layout out current).mem = projectedMemory layout out current.mem from rfl,
      projected_read h, keep]
    exact view.ram a h
  · simp [afterLookup, projectedCPU, projectedMemory, Arm64.Memory.read8, h]


theorem lookup_system {out : RegisterMachine} (kept : Kept m out) : SystemRegistersAgree m out := by
  intro r outside
  apply kept.registers
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem lookup_untouched {out : RegisterMachine}
    (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (sp : stackPointer m = frame s)
    (completed : Frame p m out) (a : Addr) (outside : ¬ (stack m).Contains a) :
    (afterLookup layout out current).mem.read8 a = current.mem.read8 a := by
  classical
  by_cases h : layout.observed a
  · apply afterLookup_preserves state
    apply completed.outside
    rintro ⟨v, inside, eq⟩
    have grant : InLoans (writeLoans s) v :=
      ⟨wholeStack s, by simp [writeLoans], find_stack_from_caller entry.stackDepth sp v inside⟩
    have matchAddr := entry.unique v grant a h (eq.trans (entry.mapping v))
    exact outside (matchAddr.symm ▸ inside)
  · simp [afterLookup, projectedCPU, projectedMemory, Arm64.Memory.read8, h]

theorem lookup_resources {out : RegisterMachine}
    (entry : Entry layout ordinary p linked s initial)
    (state : VirtualState layout m current) (sp : stackPointer m = frame s)
    (completed : Frame p m out) (resources : StageResources linked s current) :
    StageResources linked s (afterLookup layout out current) := by
  refine ⟨fun a => (resources.permits a).trans (afterLookup_permissions a),
    resources.eager.trans (projection_eager _ _ _), ?_⟩
  intro a loan
  apply Eq.trans _ (resources.readOnly a loan)
  apply lookup_untouched entry state sp completed
  intro inside
  exact entry.separated a ⟨wholeStack s, by simp [writeLoans],
    find_stack_from_caller entry.stackDepth sp a inside⟩ loan

theorem lookup_continues (entry : Entry layout ordinary p linked s initial) :
    (∀ site ∈ Discv5.NodeFind.RISCV64.sites, lookupBase linked + BitVec.ofNat 64 site.offset ≠ s.reg 1) ∧
    ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      target (lookupBase linked) + BitVec.ofNat 64 site.offset ≠ s.reg 1 := by
  obtain ⟨_, body, child, _⟩ := find_layout linked
  constructor
  · intro site hit eq
    obtain ⟨_, bound, _⟩ := Discv5.NodeFind.RISCV64.geometry hit
    apply entry.returnOutside
    rw [← eq]
    apply loanAt (r := callerCode (lookupBase linked)) (by simp [codeLoans, lookupBase]) body
      (i := site.offset)
    change site.offset + 2 ≤ 118 at bound
    change site.offset < 120
    omega
  · intro site hit eq
    obtain ⟨bound, _, _⟩ := Discv5.Model.ByteEqual.RISCV64.site_bounds hit
    apply entry.returnOutside
    rw [← eq]
    apply loanAt (r := calleeCode (lookupBase linked)) (by simp [codeLoans, lookupBase]) child
      (i := site.offset)
    change site.offset + 4 ≤ 36 at bound
    change site.offset < 36
    omega

end Discv5.ChallengeNew.RISCV64
