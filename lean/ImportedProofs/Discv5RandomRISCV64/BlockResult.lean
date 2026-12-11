import ImportedProofs.Discv5RandomRISCV64.Block

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (read64_of_bytes)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

attribute [local irreducible] staged

def counterRegion (s : CPU) : Region := ⟨s.reg 9 + 144#64,8⟩

structure BlockRegions (s : CPU) : Prop where
  output : (outputRegion s).Valid
  state : (stateRegion s).Valid
  outputState : (outputRegion s).Disjoint (stateRegion s)
  outputStack : (outputRegion s).Disjoint (wholeFrame s)
  stateStack : (stateRegion s).Disjoint (wholeFrame s)

structure RoundEffect (linked : LinkedImage) (s out : CPU) : Prop where
  pc : out.pc = wrappedAddress linked + 34#64
  stack : out.reg 2 = s.reg 2
  state : out.reg 9 = s.reg 9
  cursor : out.reg 18 = s.reg 18 + BitVec.ofNat 64 (portion s)
  remainder : remaining out = remaining s - portion s
  key : keyBytes out = keyBytes s
  counter : goldWord out 32 = goldWord s 32 + 1#64
  bytes : ∀ i < portion s, out.mem.read8 (s.reg 18 + BitVec.ofNat 64 i) =
    (Reference.outputByte (keyBytes s) (goldWord s 32) i).toBitVec
  saved : ∀ o, o + 8 ≤ 104 → out.mem.read64 (s.reg 2 + BitVec.ofNat 64 o) =
    s.mem.read64 (s.reg 2 + BitVec.ofNat 64 o)
  frame : ∀ a, ¬ (wholeFrame s).Contains a → ¬ (counterRegion s).Contains a →
    (∀ i < portion s, a ≠ s.reg 18 + BitVec.ofNat 64 i) → out.mem.read8 a = s.mem.read8 a

theorem guard_message (s : CPU) :
    keyBytes (guardState s) = keyBytes s ∧ goldWord (guardState s) 32 = goldWord s 32 := by
  constructor
  · funext i
    unfold keyBytes keyAddress
    rw [guard_reg,(guard_keeps s).2]
  · change (guardState s).mem.read64 ((guardState s).reg 9 + 144#64) = _
    rw [guard_reg,(guard_keeps s).2]

theorem block_effect {linked : LinkedImage} {s out digestOut : CPU}
    (lease : SHARegionGrant linked (guardState s)) (regions : BlockRegions s)
    (sha : CallResult (shaEntered linked (guardState s)) digestOut (message (guardState s)))
    (writes : FrameResult (shaEntered linked (guardState s)) digestOut)
    (copy : CopyEffect linked digestOut out) : RoundEffect linked s out := by
  let start := guardState s
  have ss : (wholeFrame start) = wholeFrame s := by unfold wholeFrame; rw [guard_reg]
  have state : (stateRegion start) = stateRegion s := by unfold stateRegion; rw [guard_reg]
  have ct : (counterRegion start) = counterRegion s := by unfold counterRegion; rw [guard_reg]
  have localState : (localFrame start).Disjoint (stateRegion start) := by
    intro p h
    have hold := stack_region_inside start lease.bottom p h.1
    rw [ss] at hold
    have q := h.2
    rw [state] at q
    exact regions.stateStack p ⟨q,hold⟩
  have statValid : (stateRegion start).Valid := state.symm ▸ regions.state
  have apart := scratch_apart lease.top statValid localState
  obtain ⟨_,sp,k,d,n⟩ := sha_saved sha
  have stack : out.reg 2 = s.reg 2 := (copy.stack.trans sp).trans (guard_reg s 2)
  have key : out.reg 9 = s.reg 9 := (copy.key.trans k).trans (guard_reg s 9)
  have dest : digestOut.reg 18 = s.reg 18 := d.trans (guard_reg s 18)
  have countEq : remaining digestOut = remaining s := by
    unfold remaining
    exact congrArg BitVec.toNat (n.trans (guard_reg s 19))
  have sizeEq : portion digestOut = portion s := congrArg (fun n => min n 32) countEq
  have outAt (i : Nat) (inside : i < portion s) : (outputRegion s).Contains (s.reg 18 + BitVec.ofNat 64 i) :=
    caller_region_contains_offset (outputRegion s) regions.output i (Nat.lt_of_lt_of_le inside (Nat.min_le_left ..))
  have copyOutside (a : Addr) (outside : ∀ i < portion s, a ≠ s.reg 18 + BitVec.ofNat 64 i) :
      out.mem.read8 a = digestOut.mem.read8 a := by
    apply copy.outside a
    rw [sizeEq,dest]
    exact outside
  have viaState (a : Addr) (seen : (stateRegion start).Contains a) :
      out.mem.read8 a = (staged linked start).mem.read8 a := by
    rw [state] at seen
    have preserved := copyOutside a (fun i h eq => regions.outputState a ⟨eq.symm ▸ outAt i h,seen⟩)
    exact preserved.trans (digest_outside lease writes a (fun hit =>
      regions.stateStack a ⟨seen,ss ▸ hit⟩))
  refine ⟨copy.pc,stack,key,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [copy.cursor,dest,sizeEq]
  · rw [copy.remainder,countEq,sizeEq]
  · funext i
    unfold keyBytes keyAddress
    rw [key]
    let a := s.reg 9 + 112#64 + BitVec.ofNat 64 i.val
    have active : (stateRegion start).Contains a := by
      rw [state]
      exact caller_region_contains_offset (stateRegion s) regions.state i.val (by change i.val < 40; have := i.isLt; omega)
    have kept := staged_key linked start apart i
    rw [guard_reg] at kept
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at kept
    exact (viaState a active).trans (kept.trans (congrArg (fun m : Memory => m.read8 a) (guard_keeps s).2))
  · change out.mem.read64 (out.reg 9 + 144#64) = goldWord s 32 + 1#64
    rw [key]
    have reg : s.reg 9 + 144#64 = start.reg 9 + 144#64 := congrArg (· + 144#64) (guard_reg s 9).symm
    have read := read64_of_bytes (start.reg 9 + 144#64) out.mem (staged linked start).mem (fun i => by
      apply viaState
      change (stateRegion start).Contains
        (start.reg 9 + BitVec.ofNat 64 (112 + 32) + BitVec.ofNat 64 i.val)
      rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
      exact state_offset statValid _ (by have := i.isLt; omega))
    exact (congrArg out.mem.read64 reg).trans (read.trans ((staged_counter linked start apart).trans
      (congrArg (· + 1#64) (guard_message s).2)))
  · intro i inside
    have answer := digest_then_copy sha copy i ((guard_portion s).symm ▸ inside)
    rw [guard_reg,(guard_message s).1,(guard_message s).2] at answer
    exact answer
  · intro o ho
    have atSave : s.reg 2 + BitVec.ofNat 64 o = start.reg 2 + BitVec.ofNat 64 o :=
      congrArg (· + BitVec.ofNat 64 o) (guard_reg s 2).symm
    rw [atSave]
    apply Eq.trans (read64_of_bytes _ _ _ _)
      ((digest_preserves_save lease writes o ho).trans ((saved_slot_preserved linked start apart o ho).trans
        (congrArg (fun m : Memory => m.read64 (start.reg 2 + BitVec.ofNat 64 o)) (guard_keeps s).2)))
    intro i
    apply copyOutside
    intro j hj eq
    have bounds : (localFrame start).Valid := lease.top
    have hit := caller_region_contains_offset (localFrame start) bounds (o + i.val)
      (by change o + i.val < 208; have := i.isLt; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at hit
    exact regions.outputStack _ ⟨eq.symm ▸ outAt j hj,ss ▸ stack_region_inside start lease.bottom _ hit⟩
  · intro a frame counter outside
    have forget := copyOutside a outside
    have shaForget := digest_outside lease writes a (fun h => frame (ss ▸ h))
    have prepareForget := staged_keeps_byte linked start apart a
      (fun o h i eq => by
        have bounds : ∀ o ∈ payloadSlots, o + 8 ≤ 208 := by decide +kernel
        have inside := caller_region_contains_offset (localFrame start) lease.top (o + i.val)
          (by change o + i.val < 208; have := bounds o h; have := i.isLt; omega)
        exact frame (ss ▸ stack_region_inside start lease.bottom a (eq.symm ▸ inside)))
      (fun i eq => by
        have regionFit : (counterRegion start).Valid := by
          change (start.reg 9 + 144#64).toNat + 8 ≤ 2^64
          have q : (start.reg 9 + 112#64).toNat + 40 ≤ 2^64 := statValid
          have off : start.reg 9 + 144#64 = start.reg 9 + 112#64 + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [off,BitVec.toNat_add]
          change ((start.reg 9 + 112#64).toNat + 32) % 2^64 + 8 ≤ 2^64
          rw [Nat.mod_eq_of_lt (by omega : (start.reg 9 + 112#64).toNat + 32 < 2^64)]
          omega
        have place := caller_region_contains_offset (counterRegion start) regionFit i.val i.isLt
        change a = start.reg 9 + BitVec.ofNat 64 (144 + i.val) at eq
        rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
        exact counter (ct ▸ eq.symm ▸ place))
    exact forget.trans (shaForget.trans (prepareForget.trans (congrArg (fun m : Memory => m.read8 a) (guard_keeps s).2)))

end Discv5.Random.RISCV64
