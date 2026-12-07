import Proofs.Discv5RequestMessageRISCV64Distance
import Proofs.Discv5RequestMessageRISCV64Replay
import Proofs.Discv5RequestMessageRISCV64Payload

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem uint_not_exit {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List RLPUInt.RISCV64.Access} (entry : Entry p initial base)
    (run : RLPUInt.RISCV64.Retires (storeLayout p) (uintTarget base) s trace t) :
    ∀ a ∈ trace, a.pc ≠ link initial := by
  induction run with
  | done => simp
  | next site member pc _ _ _ _ _ _ ih =>
    intro a seen
    rcases List.mem_cons.mp seen with rfl | other
    · intro eq
      have ⟨index, h, which⟩ := List.mem_iff_getElem.mp member
      have fits : ∀ i : Fin 25, (RLPUInt.RISCV64.siteAt i).offset < 76 := by decide +kernel
      have bounded : site.offset < 76 := which ▸ fits ⟨index, h⟩
      have inside := regionSpan (entry.codeValid (uintCode base) (by simp [code]))
        (offset := site.offset) (width := 1) (by change site.offset + 1 ≤ 76; omega) 0 (by decide)
      have bound : (uintCode base).Contains (uintTarget base + BitVec.ofNat 64 site.offset) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside
      change uintTarget base + BitVec.ofNat 64 site.offset = link initial at eq
      exact entry.linkApart.1 ⟨uintCode base, by simp [code], eq ▸ bound⟩
    · exact ih a other

def distanceScalarTrace (p : Placement) (s : Machine) (base : Address) (n : Nat) : List Access :=
  (uintTrace (uintTarget base) (nextDistance p s n) ((distanceWord p s n).zeroExtend 64)).map uintAccess

def distanceRoundTrace (p : Placement) (s : Machine) (base : Address) (n : Nat) : List Access :=
  (distanceArgsTrace s base n ++ [callEvent base 45]) ++
    distanceScalarTrace p s base n ++
    [event base 46, event base 47, event base 48]

theorem distance_round {p : Placement} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry p initial base) (scan : ScanCursor p initial base 41 s n)
    (checked : Equal RLPUInt.RISCV64.requirements)
    (nn : n < distanceCount p initial) (small : distanceCount p initial ≤ 3)
    (agrees : TempAgrees p initial s 10 (distanceBodySoFar p initial n))
    (identifier : TempAgrees p initial s 0 (idBytes p initial)) :
    ∃ t, Replay base (link initial) s (distanceRoundTrace p initial base n) t ∧ ScanCursor p initial base 39 t (n + 1) ∧
      TempAgrees p initial t 10 (distanceBodySoFar p initial (n + 1)) ∧
      TempAgrees p initial t 0 (idBytes p initial) ∧ (distanceRoundTrace p initial base n).length ≤ 82 ∧
      TraceGranted p initial base (distanceScalarTrace p initial base n) := by
  have nSmall : n < 3 := by omega
  let offset := 10 + (distanceBodySoFar p initial n).length
  let scalar := (distanceWord p initial n).zeroExtend 64
  let bytes := RLPUInt.ethlibReference scalar
  have bounded := distance_prepend_bound p initial (n + 1)
  rw [distance_add_one p initial n nn, List.length_append] at bounded
  have room : offset + bytes.length ≤ 37 := by
    change (distanceBodySoFar p initial n).length + bytes.length ≤ 9 * (n + 1) at bounded
    unfold offset
    omega
  obtain ⟨args, prefixRun, scan45, ptr, value, argsMem⟩ := distance_arguments entry scan nSmall
  obtain ⟨child, after, codeTrace, call, completed, cursor46, callBound, ptrAfter, memory, kept, canonical, safe⟩ :=
    invoke_uint (j := 46) entry scan45.cursor checked offset scalar room ptr value rfl (-9128) rfl (distance_call_target base)
  have position : nextDistance p initial n + BitVec.ofNat 64 bytes.length = nextDistance p initial (n + 1) := by
    unfold nextDistance
    rw [distance_add_one p initial n nn, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold bytes scalar
    rw [Nat.add_assoc]
  have ptrReady : Gpr.read (prepared base 46 after) .x10 = some (nextDistance p initial (n + 1)) :=
    (read_put_other _ _ _ _ (by decide)).trans (ptrAfter.trans (congrArg some position))
  let moved := writeAdvance base 46 after .x18 (0#64 + nextDistance p initial (n + 1)) (sitePC base 47)
  obtain ⟨r46, c46⟩ :=
    cursor46.sumAt (j := 47) entry .x18 .zero .x10 0 (nextDistance p initial (n + 1)) rfl ptrReady rfl rfl
  have wasN := (kept .x20 rfl (by decide)).trans scan45.index
  have indexReady : Gpr.read (prepared base 47 moved) .x20 = some (BitVec.ofNat 64 n) := by
    simp (config := {decide := true}) only [moved, writeAdvance, Gpr.write, Gpr.read, prepared, read_put_other, wasN]
  obtain ⟨r47, c47⟩ := c46.addAt (j := 48) entry .x20 .x20 (BitVec.ofNat 64 n) 1 indexReady rfl rfl
  obtain ⟨r48, c48⟩ := c47.jumpAt (j := 39) entry (-28) rfl rfl
  let increment := writeAdvance base 47 moved .x20 (BitVec.ofNat 64 n + (1 : BitVec 12).signExtend 64) (sitePC base 48)
  let t := jumpTo increment (sitePC base 39)
  have replay := (prefixRun.raw.append call.raw).append (Replay.ofUInt completed.1 (uint_not_exit entry completed.1))
  have path := replay.append ((r46.append r47).append r48).raw
  have exactTrace : codeTrace = uintTrace (uintTarget base) (nextDistance p initial n) scalar := canonical
  have stableRegs (r : Register) (cannot : RLPUInt.RISCV64.WritableRegister r = false)
      (isRa : r ≠ .x1) (pc : r ≠ .PC) (npc : r ≠ .nextPC) (x18 : r ≠ .x18) (x20 : r ≠ .x20) :
      t.regs.get? r = args.regs.get? r := by
    have unchanged : t.regs.get? r = after.regs.get? r := by
      unfold t jumpTo increment moved writeAdvance Gpr.write prepared
      repeat first | rw [read_put_other _ _ _ _ pc] | rw [read_put_other _ _ _ _ npc] |
        rw [read_put_other _ _ _ _ x18] | rw [read_put_other _ _ _ _ x20]
    exact unchanged.trans (kept r cannot isRa)
  have tMem : t.mem = (StoreBE.RISCV64.outputMemory (storeLayout p) args (nextDistance p initial n) bytes).mem := memory
  have segment : TempAgrees p initial t 10 (distanceBodySoFar p initial (n + 1)) := by
    rw [distance_add_one p initial n nn]
    apply temp_append entry _ _ (s := args)
    · intro i
      change ((args.mem[(p.physical _).toNat]?).getD 0) = _
      rw [argsMem]
      exact agrees i
    · exact room
    · exact tMem
  refine ⟨t, ?_, ⟨c48, ?_, ?_, ?_, ?_, ?_⟩, segment, ?_, ?_, safe⟩
  · simpa only [distanceRoundTrace, distanceScalarTrace, exactTrace, List.append_assoc, List.singleton_append] using path
  · exact (stableRegs .x26 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans scan45.scratchReg
  · exact (stableRegs .x9 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans scan45.requestReg
  · exact (stableRegs .x19 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans scan45.bodyStart
  · simp (config := {decide := true}) only [t, jumpTo, increment, moved, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  · simp (config := {decide := true}) only [t, jumpTo, increment, moved, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    have inc : BitVec.ofNat 64 n + (1 : BitVec 12).signExtend 64 = BitVec.ofNat 64 (n + 1) := by
      change BitVec.ofNat 64 n + BitVec.ofNat 64 1 = _
      rw [← BitVec.ofNat_add]
    exact congrArg some inc
  · intro i
    simp only [Nat.zero_add]
    have early : i.val < 9 := Nat.lt_of_lt_of_eq i.isLt (idBytes_length p initial)
    have outside (k : Nat) (fit : k < bytes.length) :
        (p.physical (source initial + BitVec.ofNat 64 i.val)).toNat ≠
          ((storeLayout p).physical (nextDistance p initial n + BitVec.ofNat 64 k)).toNat := by
      unfold nextDistance
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      intro equal
      exact temp_unaliased entry (by omega) (by unfold offset at room; omega) (by omega) (BitVec.eq_of_toNat_eq equal)
    have unchanged := StoreBE.RISCV64.outputMemory_frame (storeLayout p) args (nextDistance p initial n) bytes _ outside
    change (t.mem[(p.physical (source initial + BitVec.ofNat 64 i.val)).toNat]?).getD 0 = _
    rw [tMem, unchanged, argsMem]
    simpa only [Nat.zero_add] using identifier i
  · have mappedBound : (distanceScalarTrace p initial base n).length ≤ 74 := by
      unfold distanceScalarTrace
      rw [List.length_map, ← exactTrace]
      exact callBound
    simp only [distanceRoundTrace, List.length_append, distanceArgsTrace, List.length_cons, List.length_nil]
    omega

end Discv5.RequestMessage.RISCV64
