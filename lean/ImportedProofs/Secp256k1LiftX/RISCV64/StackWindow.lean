import ImportedProofs.Secp256k1LiftX.RISCV64.NativePublic

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess Region)
open Crypto.HMACSHA256 (stackRegion frame_base_end stackRegion_aligned)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModPow.RISCV64
  (Invocation ProductSite cycle cycleTrace productTrace loopTrace nestedStack workArea)

private theorem mul_spill {s : CPU} :
    ∃ group ∈ Crypto.Poly1305.RISCV64.observations Crypto.P256.ModMul.RISCV64.program s,
      Access.write (s.reg 2 - 32#64) .double ∈ group := by
  let front := Crypto.P256.ModMul.RISCV64.program.take 2
  let rest := Crypto.P256.ModMul.RISCV64.program.drop 2
  have shape : Crypto.P256.ModMul.RISCV64.program = front ++ rest := (List.take_append_drop _ _).symm
  have first : front = [Crypto.P256.ModMul.RISCV64.allocate,
      Crypto.P256.ModMul.RISCV64.saveInstruction (8, 0)] := by decide +kernel
  have reg : (Crypto.P256.ModMul.RISCV64.allocate.step s).reg 2 = s.reg 2 - 32#64 := by
    change ((s.advance 2).put 2 (s.reg 2 + (-32#64))).reg 2 = _
    simp [Crypto.RISCV64.reg_put, BitVec.sub_eq_add_neg]
  rw [shape, first]
  refine ⟨(Crypto.P256.ModMul.RISCV64.saveInstruction (8, 0)).accesses
    (Crypto.P256.ModMul.RISCV64.allocate.step s), ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, Crypto.Poly1305.RISCV64.observations]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · change Access.write (s.reg 2 - 32#64) .double ∈
      [_, Access.write ((Crypto.P256.ModMul.RISCV64.allocate.step s).reg 2 + 0#64) .double]
    rw [reg, BitVec.add_zero]
    exact List.mem_cons_of_mem _ List.mem_cons_self

attribute [local irreducible] cycle cycleTrace in
private theorem Invocation.deepest_spill {base : Addr} (invoke : Invocation base) :
    ∃ group ∈ invoke.trace, Access.write (invoke.cpu.reg 2 - 208#64) .double ∈ group := by
  let site : ProductSite := .square
  let entered := site.callee invoke.loopStart
  obtain ⟨group, seen, store⟩ := mul_spill (s := entered)
  have around : (Crypto.P256.ModMul.RISCV64.stackRegion entered).base = (invoke.cpu.reg 2 - 208#64) := by
    have sites := site.child_binding (base := base) (show invoke.loopStart.pc = base + BitVec.ofNat 64 site.offset from invoke.loop_begin)
    rw [sites.stack]
    change invoke.loopStart.reg 2 - 32#64 + BitVec.ofNat 64 0 = _
    rw [show (BitVec.ofNat 64 0 : Addr) = 0#64 from rfl, BitVec.add_zero,
      invoke.ready_pointers.stack, invoke.opened_state.stack, BitVec.sub_sub]
    rfl
  have present : group ∈ site.trace invoke.loopStart := List.mem_append_right _ seen
  have inside : group ∈ cycleTrace invoke.loopStart := by
    unfold cycleTrace productTrace
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ present))
  refine ⟨group, ?_, ?_⟩
  · unfold Invocation.trace
    apply List.mem_append_left
    apply List.mem_append_right
    change group ∈ cycleTrace invoke.loopStart ++ loopTrace 255 (cycle invoke.loopStart)
    exact List.mem_append_left _ inside
  · change Access.write (Crypto.P256.ModMul.RISCV64.stackRegion entered).base .double ∈ group at store
    rwa [around] at store

theorem candidate_deepest_spill {s : CPU} (c : PowerResources s (computedRadicand s)) :
    ∃ group ∈ candidateTrace s c, Access.write (stackAt s).base .double ∈ group := by
  obtain ⟨group, inside, spill⟩ := Invocation.deepest_spill c.invocation
  have entered : EnteredChild .candidate s.pc (computedRadicand s) (CallSite.candidate.entered (computedRadicand s)) :=
    CallSite.candidate.enters c.site
  have sp : c.invocation.cpu.reg 2 = s.reg 2 - 304#64 := entered.stack.trans c.stacked
  refine ⟨group, List.mem_append_right _ (List.mem_append_right _ inside), ?_⟩
  rw [sp, BitVec.sub_sub] at spill
  exact spill

theorem stack_geometry {s : CPU} (c : EntryResources s) :
    (stackAt s).base.toNat = (s.reg 2).toNat - 512 ∧ (stackAt s).base.toNat % 16 = 0 ∧
      (stackAt s).base.toNat + (stackAt s).bytes = (s.reg 2).toNat := by
  have fits := c.stackSize
  have base := frame_base_end (s.reg 2) 512 fits
  have aligned := stackRegion_aligned (s.reg 2) 512 c.stackAligned (by decide) fits
  have count : (stackAt s).base.toNat = (s.reg 2).toNat - 512 := by
    change (s.reg 2 - BitVec.ofNat 64 512).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact fits)]
    rfl
  exact ⟨count, aligned, base⟩

theorem stack_write_byte {s : CPU} (c : EntryResources s) {events : List (List Access)}
    (loan : ∀ group ∈ events, ∀ access ∈ group, CallAccess (scope s) (memoryEvent access))
    {group : List Access} (seen : group ∈ events) {access : Access} (member : access ∈ group)
    {address : Addr} (write : (memoryEvent access).writes address) (offOutput : ¬(outputAt s).Contains address) :
    (s.reg 2).toNat - 512 ≤ address.toNat ∧ address.toNat < (s.reg 2).toNat := by
  have writable := (loan group seen access member).2.1 address write
  have within : (stackAt s).Contains address := writable.resolve_right offOutput
  obtain ⟨low, high⟩ := within
  obtain ⟨base, _, top⟩ := stack_geometry c
  exact ⟨base ▸ low, top ▸ high⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
