import ImportedProofs.Discv5ENRDecode.ARM64PowCopyAccess
import Proofs.Secp256k1ModPow.ARMLoopReplay

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.ModPow.ARM64

theorem availableSpan_after {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {base : BitVec 64} {length : Nat} (before : availableSpan paint known base length) (trace) :
    availableSpan paint (replayWritten known trace) base length :=
  fun i small marked => replayWritten_iff.mpr (.inl (before i small marked))

theorem replayWritten_append (known : BitVec 64 → Prop) (left right : List Rlp.Baseline.Event) :
    replayWritten known (left ++ right) = replayWritten (replayWritten known left) right := by
  induction left generalizing known with
  | nil => rfl
  | cons e es ih => exact ih (Written known e)

private theorem productReady (site : ProductSite) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (left : availableSpan paint known (s.sp + site.leftOffset) 32)
    (right : availableSpan paint known (s.sp + site.rightOffset.zeroExtend 64) 32)
    (table : availableSpan paint known (s.readReg64 .x21) 40) :
    ReplayReady paint known ((site.trace s).map observationAccesses) ∧
    availableSpan paint (replayWritten known ((site.trace s).map observationAccesses))
      (s.sp + site.dstOffset) 32 := by
  unfold ProductSite.trace
  rw [List.map_append, replayReady_append, replayWritten_append]
  obtain ⟨_, dst, arg0, arg1, modulus, _, _, _⟩ := site.enter s
  let first := (decodedEvents (prepare site.rightOffset ++ [site.instruction]) s).map observationAccesses
  have effect := fieldLeafReady .mul (site.callee s) paint (replayWritten known first)
    (arg0.symm ▸ availableSpan_after left first) (arg1.symm ▸ availableSpan_after right first)
    (modulus.symm ▸ availableSpan_after table first)
  refine ⟨⟨?_,effect.1⟩,?_⟩
  · apply keccakReadyWithReads
    intro e member a read
    have safe : ((prepare site.rightOffset ++ [site.instruction]).all wrapperNoRead) = true := by
      cases site <;> decide +kernel
    rw [wrapperNoRead_events safe s e member] at read
    contradiction
  · intro i fit _
    rw [← dst]
    exact effect.2 i fit

private theorem gateReads (s : State) (bit : Fin 256) (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val)
    (e : InstructionObservation) (inTrace : e ∈ decodedEvents (examineBit ++ [skip]) s)
    (a : BitVec 64) (read : a ∈ (observationAccesses e).reads) :
    ∃ i < 32, a = s.readReg64 .x20 + BitVec.ofNat 64 i := by
  obtain ⟨n, fits, eq⟩ := List.mem_iff_getElem.mp inTrace
  rw [← eq] at read
  have small : n < 4 := fits
  interval_cases n
  · exact nomatch read
  · let shifted := (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC
    have first : execInstWithSvc noSyscalls (.bitfield .W64 .UBFM .x9 .x22 6 63) s = shifted := by
      change (s.writeReg64 .x9 (s.readReg64 .x22 >>> 6)).advancePC = _
      rw [counter]
    change a ∈ (List.range 8).map (fun j =>
      (evalAddrMode (execInstWithSvc noSyscalls (.bitfield .W64 .UBFM .x9 .x22 6 63) s)
        (.RegOffset .x20 .x9 .UXTX 3)).1 + BitVec.ofNat 64 j) at read
    rw [first] at read
    have bitSmall : bit.val < 256 := bit.isLt
    have index : ((BitVec.ofNat 64 bit.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (bit.val / 64)) := by
      apply BitVec.eq_of_toNat_eq
      have fit : bit.val % 18446744073709551616 = bit.val := Nat.mod_eq_of_lt (by omega)
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm, fit]
    have addr : (evalAddrMode shifted (.RegOffset .x20 .x9 .UXTX 3)).1 =
        s.readReg64 .x20 + BitVec.ofNat 64 (8 * (bit.val / 64)) := by
      change shifted.readReg64 .x20 + (shifted.readReg64 .x9 <<< 3) = _
      simp (config := {decide := true}) [shifted, Reg.x20, Reg.x9, index]
    rw [addr] at read
    obtain ⟨j, bound, rfl⟩ := List.mem_map.mp read
    have jSmall := List.mem_range.mp bound
    exact ⟨8 * (bit.val / 64) + j, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · exact nomatch read
  · exact nomatch read

theorem powCycleReady (s : State) (bit : Fin 256) (ready : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (localBase : availableSpan paint known s.sp 32)
    (acc : availableSpan paint known (s.sp + 32#64) 32)
    (exp : availableSpan paint known (s.readReg64 .x20) 32)
    (table : availableSpan paint known (s.readReg64 .x21) 40) :
    ReplayReady paint known ((cycleTrace s).map observationAccesses) := by
  let mulOut := ProductSite.square.result s
  let squared := savedSquare s
  let squareTrace := (ProductSite.square.trace s).map observationAccesses
  let copyTrace := (decodedEvents saveSquare mulOut).map observationAccesses
  let gateTrace := (decodedEvents (examineBit ++ [skip]) squared).map observationAccesses
  have sq := (square_effect s ready).1
  have gate := branch_effect squared bit sq.ready (sq.regs.counter.trans counter)
  obtain ⟨sqReady,spare⟩ := productReady .square s paint known acc acc table
  obtain ⟨_,_,_,_,_,stack,_⟩ :=
    ProductSite.square.serial_product s (ProductSite.square.operands s ready)
  have copyReady : ReplayReady paint (replayWritten known squareTrace) copyTrace := by
    refine (powCopyReady mulOut .sp .sp 32 64 (by decide) paint _ ?_).1
    change availableSpan paint _ ((ProductSite.square.result s).sp + 64#64) 32
    rw [stack]
    exact spare
  have gateReady : ReplayReady paint (replayWritten (replayWritten known squareTrace) copyTrace)
      gateTrace := by
    apply keccakReadyWithReads
    intro e member a read marked
    obtain ⟨i, small, rfl⟩ := gateReads squared bit (sq.regs.counter.trans counter) e member a read
    rw [sq.regs.exponent] at marked ⊢
    exact availableSpan_after (availableSpan_after exp _) _ i small marked
  unfold cycleTrace
  rw [List.map_append, replayReady_append]
  constructor
  · unfold productTraces
    rw [List.map_append, replayReady_append, List.map_append, replayReady_append,
      List.map_append, replayReady_append, replayWritten_append, replayWritten_append,
      replayWritten_append]
    refine ⟨⟨⟨sqReady,copyReady⟩,gateReady⟩, ?_⟩
    split
    · refine (productReady .multiply (branch squared) paint _ ?_ ?_ ?_).1
      · rw [gate.regs.stack, sq.regs.stack]
        exact availableSpan_after (availableSpan_after spare _) _
      · rw [gate.regs.stack, sq.regs.stack]
        change availableSpan paint _ (s.sp + 0#64) 32
        rw [BitVec.add_zero]
        exact availableSpan_after (availableSpan_after (availableSpan_after localBase _) _) _
      · rw [gate.regs.table, sq.regs.table]
        exact availableSpan_after (availableSpan_after (availableSpan_after table _) _) _
    · exact trivial
  · apply keccakReadyWithReads
    intro e member a read
    rw [wrapperNoRead_events (ops := latch) (by decide +kernel) (products s) e member] at read
    exact False.elim (List.not_mem_nil read)

theorem powLoopReady (rounds : Nat) (s : State) (fits : rounds ≤ 256) (ready : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 (rounds - 1)) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (localBase : availableSpan paint known s.sp 32)
    (acc : availableSpan paint known (s.sp + 32#64) 32)
    (exp : availableSpan paint known (s.readReg64 .x20) 32)
    (table : availableSpan paint known (s.readReg64 .x21) 40) :
    ReplayReady paint known ((loopTrace rounds s).map observationAccesses) := by
  induction rounds generalizing s known with
  | zero => trivial
  | succ n ih =>
    let bit : Fin 256 := ⟨n, by omega⟩
    have current := cycle_effect s bit ready counter
    rw [loopTrace, List.map_append, replayReady_append]
    refine ⟨powCycleReady s bit ready counter paint known localBase acc exp table, ?_⟩
    by_cases empty : n = 0
    · subst n
      exact trivial
    · refine ih (cycle s) (by omega) current.ready
        (current.index.trans (successor_index n (by omega))) _ ?_ ?_ ?_ ?_
      · rw [current.stack]
        exact availableSpan_after localBase _
      · rw [current.stack]
        exact availableSpan_after acc _
      · rw [current.exponent]
        exact availableSpan_after exp _
      · rw [current.table]
        exact availableSpan_after table _

end Discv5.ENRDecode.ARM64
