import ImportedProofs.Discv5SendWhoareyouRISCV64.PacketRun
import ImportedProofs.Discv5SendWhoareyouRISCV64.Restore

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 13000

noncomputable def afterSend (layout : TranslatedMemory) (out : RegisterMachine) (current : CPU) : CPU :=
  projectedCPU out (projectedMemory layout out current.mem)

theorem afterSend_view {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU}
    {resume : Addr} (pc : out.regs.get? .PC = some resume) (present : Populated out) :
    VirtualState layout out (afterSend layout out current) := by
  refine ⟨⟨?_, ?_⟩, fun _ h => (projected_read h).symm⟩
  · change out.regs.get? .PC = some ((out.regs.get? .PC).getD 0)
    rw [pc]
    rfl
  · intro r
    rw [show (afterSend layout out current).reg r = (readGpr out r).getD 0 from
      projected_reg out _ r]
    have live := present r
    cases eq : readGpr out r with
    | none => simp [eq] at live
    | some _ => rfl

theorem afterSend_pc {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU}
    {resume : Addr} (pc : out.regs.get? .PC = some resume) :
    (afterSend layout out current).pc = resume := by
  change (out.regs.get? .PC).getD 0 = _
  rw [pc]
  rfl

theorem afterSend_stack {layout : TranslatedMemory} {child out : RegisterMachine}
    {current incoming : CPU} (view : VirtualState layout child incoming)
    (stack : out.regs.get? .x2 = child.regs.get? .x2)
    (same : incoming.reg 2#5 = current.reg 2#5) :
    (afterSend layout out current).reg 2#5 = current.reg 2#5 := by
  have read := view.regs.gprs 2
  change (child.regs.get? .x2).map id = _ at read
  rw [Option.map_id] at read
  rw [show (afterSend layout out current).reg 2#5 = (readGpr out 2#5).getD 0 from
    projected_reg out _ _]
  change ((out.regs.get? .x2).map id).getD 0 = _
  rw [Option.map_id, stack, read]
  exact same

theorem afterSend_permissions {layout : TranslatedMemory} {out : RegisterMachine} {current : CPU} :
    SamePermission current (afterSend layout out current) :=
  fun a => (projected_permissions_rwx layout out current.mem a).symm

theorem afterSend_preserves {layout : TranslatedMemory} {before out : RegisterMachine} {current : CPU}
    (view : VirtualState layout before current) {a : Addr}
    (keep : out.mem[(layout.backing a).toNat]? = before.mem[(layout.backing a).toNat]?) :
    (afterSend layout out current).mem.read8 a = current.mem.read8 a := by
  classical
  by_cases h : layout.observed a
  · rw [show (afterSend layout out current).mem = projectedMemory layout out current.mem from rfl,
      projected_read h, keep]
    exact view.ram a h
  · simp [afterSend, projectedCPU, projectedMemory, Arm64.Memory.read8, h]

theorem afterSend_preserves_word {layout : TranslatedMemory} {before out : RegisterMachine}
    {current : CPU} (view : VirtualState layout before current) (address : Addr)
    (keep : ∀ i < 8, out.mem[(layout.backing (address + BitVec.ofNat 64 i)).toNat]? =
      before.mem[(layout.backing (address + BitVec.ofNat 64 i)).toNat]?) :
    (afterSend layout out current).mem.read64 address = current.mem.read64 address := by
  apply read64_of_bytes
  intro i
  exact afterSend_preserves view (keep i i.isLt)

theorem publication_preserves {p : Discv5.Bucket.RISCV64.Placement} {before out : RegisterMachine}
    {a : Addr} {challenge : Challenge} (sent : publication p before out challenge)
    (outsideStack : ¬Discv5.SendPacket.RISCV64.privatePhysical p before a)
    (outsideOutput : 120 ≤ Discv5.Action.RISCV64.available p before →
      ¬Discv5.SendPacket.RISCV64.outputPhysical p before a) :
    out.mem[a.toNat]? = before.mem[a.toNat]? := by
  dsimp only [publication] at sent
  by_cases fits : 120 ≤ Discv5.Action.RISCV64.available p before
  · rw [reference_fits _ _ _ fits] at sent
    exact sent.2 a outsideStack (outsideOutput fits)
  · rw [reference_short _ _ _ (Nat.lt_of_not_ge fits)] at sent
    exact sent a outsideStack

theorem afterSend_text {binary : Binary} {base : Addr} {layout : TranslatedMemory}
    {before out : RegisterMachine} {original current : CPU}
    {p : Discv5.Bucket.RISCV64.Placement} {challenge : Challenge}
    (view : VirtualState layout before current) (text : CallerText binary base original current)
    (sent : publication p before out challenge)
    (outside : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      let phys := layout.backing (base + BitVec.ofNat 64 i)
      ¬Discv5.SendPacket.RISCV64.privatePhysical p before phys ∧
      (120 ≤ Discv5.Action.RISCV64.available p before →
      ¬Discv5.SendPacket.RISCV64.outputPhysical p before phys)) :
    CallerText binary base original (afterSend layout out current) :=
  text.after afterSend_permissions (fun i hi =>
    afterSend_preserves view (publication_preserves sent (outside i hi).1 (outside i hi).2))

theorem afterSend_spills {layout : TranslatedMemory} {before out : RegisterMachine}
    {original current : CPU} {p : Discv5.Bucket.RISCV64.Placement} {challenge : Challenge}
    (view : VirtualState layout before current)
    (sent : publication p before out challenge)
    (stack : (afterSend layout out current).reg 2 = current.reg 2)
    (spills : ∀ u ∈ saveLocations, current.mem.read64 (current.reg 2 + BitVec.ofNat 64 u.2) = original.reg u.1)
    (outside : ∀ u ∈ saveLocations, ∀ i < 8,
      let phys := layout.backing (current.reg 2 + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 i)
      ¬Discv5.SendPacket.RISCV64.privatePhysical p before phys ∧
      (120 ≤ Discv5.Action.RISCV64.available p before →
      ¬Discv5.SendPacket.RISCV64.outputPhysical p before phys)) :
    ∀ u ∈ saveLocations,
      (afterSend layout out current).mem.read64
        ((afterSend layout out current).reg 2 + BitVec.ofNat 64 u.2) = original.reg u.1 := by
  intro u hu
  rw [stack, ← spills u hu]
  apply afterSend_preserves_word view
  intro i hi
  exact publication_preserves sent (outside u hu i hi).1 (outside u hu i hi).2

set_option maxHeartbeats 3200000 in
theorem afterSend_return {binary : Binary} {base : Addr} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {out entered resumed : RegisterMachine} {original current : CPU}
    (platform : PeerPlatform layout ordinary entered original)
    (projected : VirtualState layout resumed (afterSend layout out current))
    (resume : out.regs.get? .PC = some (Callee.sendPacket.resume base))
    (system : SystemRegistersAgree entered resumed) (metadata : RAMFrame ordinary entered resumed)
    (caller : CallerText binary base original (afterSend layout out current))
    (rights : SamePermission original current)
    (stack : (afterSend layout out current).reg 2 = original.reg 2 - 112#64)
    (even : (original.reg 1).toNat % 2 = 0)
    (spill : ∀ u ∈ saveLocations,
      (afterSend layout out current).mem.read64
        ((afterSend layout out current).reg 2 + BitVec.ofNat 64 u.2) = original.reg u.1)
    (loads : ∀ e ∈ Fragment.leave.data (afterSend layout out current),
      e.permitted (afterSend layout out current).mem = true)
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = (Fragment.leave.events (afterSend layout out current)).length) :
    ∃ final asts, ObservedPath layout ordinary original resumed peers asts final
      (Fragment.leave.events (afterSend layout out current)) ∧
      VirtualState layout final (Fragment.leave.run (afterSend layout out current)) ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      let returned := Fragment.leave.run (afterSend layout out current)
      returned.pc = original.reg 1 ∧ returned.reg 2 = original.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → returned.reg u.1 = original.reg u.1) ∧
      returned.mem = (afterSend layout out current).mem := by
  have baseEven : base.toNat % 2 = 0 := by
    have a := caller.alignment
    omega
  have pc : (afterSend layout out current).pc = base + BitVec.ofNat 64 Fragment.leave.entryOffset :=
    afterSend_pc resume
  have same : SamePermission original (afterSend layout out current) :=
    fun a => (rights a).trans (afterSend_permissions a)
  obtain ⟨final, asts, run, view, stable, frame, _⟩ := Fragment.leave.retire_with_peers
    binary base platform projected system same metadata baseEven pc
    caller.loaded caller.readonly caller.executable loads peers ticks
  exact ⟨final, asts, run, view, system.trans stable, metadata.trans frame,
    return_words stack even spill⟩

end Discv5.SendWhoareyou.RISCV64
