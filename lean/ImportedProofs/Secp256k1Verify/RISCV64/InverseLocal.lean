import ImportedProofs.Secp256k1Verify.RISCV64.ScalarLocal
import ImportedProofs.Secp256k1Verify.RISCV64.PowerReplay

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont referenceValue)
open Crypto.P256.ModPow.RISCV64 (initialModulus initialInverse initialBase initialOne initialExponent
  read_limbs_of_agreement read_word_of_agreement)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def inverseWork (s : CPU) := regionSlice (stack s) 784 208

structure InverseResult (s u t : CPU) : Prop where
  pc : t.pc = s.pc + 0x5e4#64
  state : ScalarState s t
  value : localWord s t 640 = referenceValue order (localWord s u 736) (order - 2)
  frame : ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 32).Contains p →
    t.mem.cells p = u.mem.cells p

attribute [local irreducible] Site.calledState

structure InverseTrace (s u : CPU) (events : List (List Access)) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 inverseSite.argumentOffset
  sp : u.reg 2 = s.reg 2 - 944#64
  orderPtr : u.reg 25 = s.pc + 0x1820#64
  exponent : initialExponent (inverseSite.calledState u) = order - 2
  child : PowerTrace s u events

theorem CallableEntry.inverse_local_observed {s u : CPU} {history : List (List Access)} (h : CallableEntry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 inverseSite.argumentOffset)
    (state : ScalarState s u) (baseBound : localWord s u 736 < order) :
    ∃ t events, Replay (images s.pc) u events t ∧ InverseResult s u t ∧
      events.length ≤ (observations inverseSite.path u).length + Crypto.P256.ModPow.RISCV64.verifyStepBound ∧ InverseTrace s u events := by
  let c := inverseSite.calledState u
  obtain ⟨_, call⟩ := h.geometry.linked_child_entry inverseSite past pc
  have g := inverse_geometry state.stack state.orderPtr call
  have fromImage (p : Addr) (hit : (linked s).Contains p) : c.mem.cells p = s.mem.cells p := by
    rw [show c.mem = u.mem from call.memory]
    exact state.stable p hit
  have tableFit : 0x1820 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have tableValid := regionSlice_valid (linked s) 0x1820 72 h.geometry.imageRead.extent tableFit
  have tableInside := regionSlice_inside (linked s) 0x1820 72 h.geometry.imageRead.extent tableFit
  have same (p : Addr) (hit : (regionSlice (linked s) 0x1820 72).Contains p) := fromImage p (tableInside p hit)
  have nth (off : Nat) (bound : off + 8 ≤ 72) :=
    read_word_of_agreement s.mem c.mem (regionSlice (linked s) 0x1820 72) tableValid same off bound
  have modulus : initialModulus c = order := by
    change (readLimbs c.mem (Crypto.P256.ModPow.RISCV64.configuration c).base).value = order
    rw [g.config, read_limbs_of_agreement s.mem c.mem _ tableValid (by decide : 32 ≤ 72) same]
    exact curve.orderValue
  have inverse : initialInverse c = montgomeryWord := by
    have addr : (regionSlice (linked s) 0x1820 72).base + BitVec.ofNat 64 32 =
        s.pc + BitVec.ofNat 64 (orderRecordOffset + 32) := by
      change s.pc + 0x1820#64 + 32#64 = s.pc + 0x1840#64
      rw [BitVec.add_assoc]
      rfl
    change (c.mem.read64 ((Crypto.P256.ModPow.RISCV64.configuration c).base + 32#64)).toNat = montgomeryWord
    rw [g.config, nth 32 (by decide), addr, curve.orderInverse]
    decide
  have one : initialOne c = encodeMont (initialModulus c) 1 := by
    change (readLimbs c.mem ((Crypto.P256.ModPow.RISCV64.configuration c).base + 40#64)).value = encodeMont (initialModulus c) 1
    rw [modulus, g.config]
    have number : readLimbs c.mem ((regionSlice (linked s) 0x1820 72).base + 40#64) =
        readLimbs s.mem (s.pc + BitVec.ofNat 64 (orderRecordOffset + 40)) := by
      unfold readLimbs
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [nth 40 (by decide), nth 48 (by decide), nth 56 (by decide), nth 64 (by decide)]
      simp only [regionSlice, linked, orderRecordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [number]
    exact curve.orderOne
  have exponent : initialExponent c = order - 2 := by
    have fit : 0x1948 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
    change (readLimbs c.mem (Crypto.P256.ModPow.RISCV64.exponentInput c).base).value = order - 2
    rw [g.exponent, read_limbs_of_agreement s.mem c.mem _ (regionSlice_valid _ _ _ h.geometry.imageRead.extent fit)
      (by decide : 32 ≤ 32) (fun p hit => fromImage p (regionSlice_inside _ _ _ h.geometry.imageRead.extent fit p hit))]
    exact curve.orderExponent
  have reduced : initialBase c = localWord s u 736 := by
    change (readLimbs c.mem (Crypto.P256.ModPow.RISCV64.input c).base).value = localWord s u 736
    rw [g.source, show c.mem = u.mem from call.memory]
    rfl
  obtain ⟨t, events, run, pc', sp', bound, saved, value, effect, trace⟩ :=
    h.power_child past pc state.stack state.orderPtr
      (by rw [modulus, inverse]; exact modulus_record) (by rw [reduced, modulus]; exact baseBound) one
  have target : Crypto.P256.ModPow.RISCV64.destination c = pointSlot s 640 32 := g.output
  have frame (p : Addr) (noWork : ¬ (inverseWork s).Contains p) (noDst : ¬ (pointSlot s 640 32).Contains p) :
      t.mem.cells p = u.mem.cells p := by
    apply effect p
    · rwa [g.work]
    · rwa [target]
  refine ⟨t, events, run, ⟨pc', ⟨sp'.trans state.stack, ?_, ?_, ?_⟩, ?_, frame⟩, bound, ⟨pc,state.stack,state.orderPtr,exponent,trace⟩⟩
  · exact (saved ⟨5, by decide⟩).trans (call.output.trans state.output)
  · exact (saved ⟨10, by decide⟩).trans (call.orderPtr.trans state.orderPtr)
  · intro p hit
    have dstFit : 1632 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
    have workFit : 784 + 208 ≤ (stack s).bytes := by change _ ≤ 1936; decide
    exact (frame p (fun w => h.geometry.stackImage p
      ⟨regionSlice_inside _ _ _ h.geometry.stackRead.extent workFit p w,hit⟩)
      (fun w => h.geometry.stackImage p
      ⟨regionSlice_inside _ _ _ h.geometry.stackRead.extent dstFit p w,hit⟩)).trans (state.stable p hit)
  · rw [target, modulus, reduced, exponent] at value
    exact value

theorem CallableEntry.inverse_local {s u : CPU} {history : List (List Access)} (h : CallableEntry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 inverseSite.argumentOffset)
    (state : ScalarState s u) (baseBound : localWord s u 736 < order) :
    ∃ t events, Replay (images s.pc) u events t ∧ InverseResult s u t ∧
      events.length ≤ (observations inverseSite.path u).length + Crypto.P256.ModPow.RISCV64.verifyStepBound := by
  obtain ⟨t,events,replay,result,bound,_⟩ := h.inverse_local_observed curve past pc state baseBound
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
