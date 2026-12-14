import ImportedProofs.Discv5ENRDecode.ARM64LiftBodyAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address copyWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

def safePointCopyRegister (r : Nat) : Bool := decide (r < 9 ∨ 14 < r)

def StablePointCopyRegister (r : Reg) : Prop :=
  r = .sp ∨ ∃ i : BitVec 5, r = .gpr i ∧ safePointCopyRegister i.toNat = true

theorem pointCopyStack (s : State) (dst src : Reg) (outOff inOff : BitVec 12) :
    (runDecoded (copyWords dst src outOff inOff) s).sp = s.sp := by
  let prep := [address .x13 src inOff, address .x14 dst outOff]
  let l0 : Instr := .ldp .W64 false .x9 .x10 (.Offset .x13 0)
  let l1 : Instr := .ldp .W64 false .x11 .x12 (.Offset .x13 16)
  let s0 : Instr := .stp .W64 .x9 .x10 (.Offset .x14 0)
  let s1 : Instr := .stp .W64 .x11 .x12 (.Offset .x14 16)
  have load0 (t : State) : (runDecoded [l0] t).sp = t.sp := by
    simp (config := {decide := true}) [l0, runDecoded, execInstWithSvc, execLdp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.writeReg, State.advancePC,
      State.setStatus, Reg.x9, Reg.x10, Reg.x13]
    split <;> rfl
  have load1 (t : State) : (runDecoded [l1] t).sp = t.sp := by
    simp (config := {decide := true}) [l1, runDecoded, execInstWithSvc, execLdp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.writeReg, State.advancePC,
      State.setStatus, Reg.x11, Reg.x12, Reg.x13]
    split <;> rfl
  have store0 (t : State) : (runDecoded [s0] t).sp = t.sp := by
    simp (config := {decide := true}) [s0, runDecoded, execInstWithSvc, execStp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.setMem, State.advancePC,
      State.setStatus, Reg.x14]
    split <;> rfl
  have store1 (t : State) : (runDecoded [s1] t).sp = t.sp := by
    simp (config := {decide := true}) [s1, runDecoded, execInstWithSvc, execStp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.setMem, State.advancePC,
      State.setStatus, Reg.x14]
    split <;> rfl
  change (runDecoded (prep ++ [l0] ++ [l1] ++ [s0] ++ [s1]) s).sp = s.sp
  rw [run_append, store1, run_append, store0, run_append, load1, run_append, load0]
  rfl

private theorem pointCopyKeeps {r : Reg} (stable : StablePointCopyRegister r) (s : State)
    (dst src : Reg) (outOff inOff : BitVec 12) :
    (runDecoded (copyWords dst src outOff inOff) s).readReg64 r = s.readReg64 r := by
  rcases stable with rfl | ⟨r, rfl, keep⟩
  · exact pointCopyStack s dst src outOff inOff
  · exact (decoded_register_frame safePointCopyRegister _ s
      (show (copyWords dst src outOff inOff).all _ = true from by rfl)).regs r keep

private theorem pointCopyDifferent {r : Reg} (stable : StablePointCopyRegister r) : r ≠ .x13 := by
  rcases stable with rfl | ⟨r, rfl, keep⟩
  · decide
  · intro same
    have r13 : r = 13#5 := by
      change Reg.gpr r = Reg.gpr 13#5 at same
      exact Reg.gpr.inj same
    subst r
    contradiction

def pointCopy96 (dst src : Reg) (outOff inOff : Nat) : List Instr :=
  copyWords dst src outOff inOff ++
    copyWords dst src (BitVec.ofNat 12 (outOff + 32)) (BitVec.ofNat 12 (inOff + 32)) ++
    copyWords dst src (BitVec.ofNat 12 (outOff + 64)) (BitVec.ofNat 12 (inOff + 64))

private theorem pointCopyOffset (off : Nat) (fit : off < 4096) :
    (BitVec.ofNat 12 off).zeroExtend 64 = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  have : off < 18446744073709551616 := by omega
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt this]

theorem pointCopy96Keeps {r : Reg} (stable : StablePointCopyRegister r)
    (s : State) (dst src : Reg) (outOff inOff : Nat) :
    (runDecoded (pointCopy96 dst src outOff inOff) s).readReg64 r = s.readReg64 r := by
  simp only [pointCopy96, run_append, pointCopyKeeps stable]

attribute [local irreducible] runDecoded decodedEvents

theorem pointCopy96Ready (s : State) (dst src : Reg) (outOff inOff : Nat)
    (dstReg : StablePointCopyRegister dst) (srcReg : StablePointCopyRegister src)
    (dstFit : outOff + 64 < 4096) (srcFit : inOff + 64 < 4096)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : availableSpan paint known (s.readReg64 src + BitVec.ofNat 64 inOff) 96) :
    let trace := decodedEvents (pointCopy96 dst src outOff inOff) s
    ReplayReady paint known (trace.map observationAccesses) ∧
    ∀ i < 96, replayWritten known (trace.map observationAccesses)
      (s.readReg64 dst + BitVec.ofNat 64 outOff + BitVec.ofNat 64 i) := by
  let first := copyWords dst src outOff inOff
  let second := copyWords dst src (BitVec.ofNat 12 (outOff + 32)) (BitVec.ofNat 12 (inOff + 32))
  let third := copyWords dst src (BitVec.ofNat 12 (outOff + 64)) (BitVec.ofNat 12 (inOff + 64))
  let a := runDecoded first s
  let b := runDecoded second a
  let e0 := decodedEvents first s
  let e1 := decodedEvents second a
  let e2 := decodedEvents third b
  let later := replayWritten known (e0.map observationAccesses)
  let last := replayWritten later (e1.map observationAccesses)
  have copy (cpu : State) (off : Nat) (small : off ≤ 64) (facts : BitVec 64 → Prop)
      (keepSrc : cpu.readReg64 src = s.readReg64 src) (keepDst : cpu.readReg64 dst = s.readReg64 dst)
      (slice : availableSpan paint facts (s.readReg64 src + BitVec.ofNat 64 inOff + BitVec.ofNat 64 off) 32) :
      let trace := decodedEvents (copyWords dst src (BitVec.ofNat 12 (outOff + off)) (BitVec.ofNat 12 (inOff + off))) cpu
      ReplayReady paint facts (trace.map observationAccesses) ∧
      ∀ i < 32, replayWritten facts (trace.map observationAccesses)
        (s.readReg64 dst + BitVec.ofNat 64 outOff + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    have offIn : (↑(inOff + off) : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (inOff + off) :=
      pointCopyOffset _ (by omega)
    have offOut : (↑(outOff + off) : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (outOff + off) :=
      pointCopyOffset _ (by omega)
    have ready : availableSpan paint facts (cpu.readReg64 src + (↑(inOff + off) : BitVec 12).zeroExtend 64) 32 := by
      rw [offIn, keepSrc, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact slice
    obtain ⟨checked, wrote⟩ := powCopyReady cpu dst src (BitVec.ofNat 12 (outOff + off)) (BitVec.ofNat 12 (inOff + off))
      (pointCopyDifferent dstReg) paint facts ready
    refine ⟨checked, fun i valid => ?_⟩
    have exactly : cpu.readReg64 dst + (↑(outOff + off) : BitVec 12).zeroExtend 64 =
        (s.readReg64 dst + BitVec.ofNat 64 outOff) + BitVec.ofNat 64 off := by
      rw [offOut, keepDst, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← exactly]
    exact wrote i valid
  obtain ⟨r0, w0⟩ := copy s 0 (by decide) known rfl rfl (availableSpan_slice source 0 32 (by decide))
  obtain ⟨r1, w1⟩ := copy a 32 (by decide) later (pointCopyKeeps srcReg _ _ _ _ _)
    (pointCopyKeeps dstReg _ _ _ _ _) (availableSpan_after (availableSpan_slice source 32 32 (by decide)) _)
  obtain ⟨r2, w2⟩ := copy b 64 (by decide) last
    ((pointCopyKeeps srcReg _ _ _ _ _).trans (pointCopyKeeps srcReg _ _ _ _ _))
    ((pointCopyKeeps dstReg _ _ _ _ _).trans (pointCopyKeeps dstReg _ _ _ _ _))
    (availableSpan_after (availableSpan_after (availableSpan_slice source 64 32 (by decide)) _) _)
  have traceEq : decodedEvents (pointCopy96 dst src outOff inOff) s = e0 ++ e1 ++ e2 := by
    simp only [pointCopy96, e0, e1, e2, first, second, third, b, a, decodedEvents_append, run_append]
  rw [traceEq]
  simp only [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨⟨r0, r1⟩, r2⟩, ?_⟩
  intro i small
  by_cases low : i < 32
  · apply replayWritten_iff.mpr
    left
    apply replayWritten_iff.mpr
    exact .inl (by simpa using w0 i low)
  by_cases middle : i < 64
  · apply replayWritten_iff.mpr
    left
    have bytes := w1 (i - 32) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega] at bytes
    exact bytes
  · have bytes := w2 (i - 64) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 + (i - 64) = i by omega] at bytes
    exact bytes

theorem availableSpan_join {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {base : BitVec 64} {left right : Nat} (a : availableSpan paint known base left)
    (b : availableSpan paint known (base + BitVec.ofNat 64 left) right) :
    availableSpan paint known base (left + right) := by
  intro i fits marked
  by_cases before : i < left
  · exact a i before marked
  · have same : base + BitVec.ofNat 64 i =
        (base + BitVec.ofNat 64 left) + BitVec.ofNat 64 (i - left) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show left + (i - left) = i by omega]
    rw [same] at marked ⊢
    exact b (i - left) (by omega) marked

end Discv5.ENRDecode.ARM64
