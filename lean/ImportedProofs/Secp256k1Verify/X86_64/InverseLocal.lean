import ImportedProofs.Secp256k1Verify.X86_64.ScalarLocal
import ImportedProofs.Secp256k1Verify.X86_64.PowerReplay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets regionSlice_subset)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont referenceValue)
open Crypto.P256.ModPow.X86_64 (initialModulus initialInverse initialBase initialOne initialExp
  read_limbs_of_agreement read_word_of_agreement exponentInput constants returnSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def inverseWork (s : Cpu) := regionSlice (stack s) 736 184

structure InverseResult (s u t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x2b6#64
  state : ScalarState s t
  value : localWord s t 640 = referenceValue order (localWord s u 736) (order - 2)
  frame : ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 32).Contains p →
    t.mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

structure InverseTrace (s u : Cpu) (events : List Event) : Prop where
  pc : u.rip = s.rip + BitVec.ofNat 64 inverseSite.argumentOffset
  sp : u.regs.get .rsp = s.regs.get .rsp - 888#64
  orderPtr : u.regs.get .r15 = s.rip + 0x1830#64
  live : u.ms = none
  exponent : initialExp (inverseSite.calledState u) = order - 2
  child : PowerTrace s u events

theorem Entry.inverse_local_observed {s u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s history u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 inverseSite.argumentOffset)
    (state : ScalarState s u) (baseBound : localWord s u 736 < order) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ InverseResult s u t ∧
      events.length ≤ (inverseSite.trace u).length + Crypto.P256.ModPow.X86_64.stepBound ∧ InverseTrace s u events := by
  let c := inverseSite.calledState u
  let root := h.executable .verify
  obtain ⟨_, prepared, _, regs, mem, _⟩ :=
    h.linked_child_entry inverseSite pc state.live state.stack (past.keeps_code root (h.code .verify))
  have g := inverse_geometry state.stack state.orderPtr prepared regs
  have callSP : c.regs.get .rsp = u.regs.get .rsp - 8#64 := by rw [show c.regs = _ from regs, Regs.get_set_same]
  have room : 736 + 184 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have workInside := regionSlice_inside _ 736 184 h.stackRead.extent room
  have frameInside := regionSlice_subset (stack s) 736 176 736 184 h.stackRead.extent (by decide) (by decide) room
  have linkInside := regionSlice_subset (stack s) 912 8 736 184 h.stackRead.extent (by decide) (by decide) room
  have callFrame (p : Val) (away : ¬ (inverseWork s).Contains p) : c.mem.read p = u.mem.read p := by
    have linkPtr : (returnSlot c).base = u.regs.get .rsp - 8#64 := callSP
    rw [show c.mem = _ from mem]
    apply store64_outside
    rw [← linkPtr, g.link]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ h.stackRead.extent (by change _ ≤ 1808; decide)) p
      (fun hit => away (linkInside p hit))
  have fromImage (p : Val) (hit : (linked s).Contains p) : c.mem.read p = s.mem.read p :=
    (callFrame p (fun onStack => h.stackCode p ⟨workInside p onStack, hit⟩)).trans (state.stable p hit)
  have tableFit : 0x1830 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have tableValid := regionSlice_valid (linked s) 0x1830 72 h.image.extent tableFit
  have tableInside := regionSlice_inside (linked s) 0x1830 72 h.image.extent tableFit
  have same (p : Val) (hit : (regionSlice (linked s) 0x1830 72).Contains p) := fromImage p (tableInside p hit)
  have nth (off : Nat) (bound : off + 8 ≤ 72) :=
    read_word_of_agreement s.mem c.mem (regionSlice (linked s) 0x1830 72) tableValid same off bound
  have modulus : initialModulus c = order := by
    change (readLimbs c.mem (Crypto.P256.ModPow.X86_64.constants c).base).value = order
    rw [g.config, read_limbs_of_agreement s.mem c.mem _ tableValid (by decide : 32 ≤ 72) same]
    exact curve.orderValue
  have inverse : initialInverse c = montgomeryWord := by
    have l : (regionSlice (linked s) 0x1830 72).base + BitVec.ofNat 64 32 =
        s.rip + BitVec.ofNat 64 (orderRecordOffset + 32) := by
      change s.rip + 0x1830#64 + 32#64 = s.rip + 0x1850#64
      rw [BitVec.add_assoc]
      rfl
    change (c.mem.readSize .q ((Crypto.P256.ModPow.X86_64.constants c).base + 32#64)).toNat = montgomeryWord
    rw [g.config, nth 32 (by decide), l, curve.orderInverse]
    decide
  have one : initialOne c = encodeMont (initialModulus c) 1 := by
    change (readLimbs c.mem ((Crypto.P256.ModPow.X86_64.constants c).base + 40#64)).value = encodeMont (initialModulus c) 1
    rw [modulus, g.config]
    have number : readLimbs c.mem ((regionSlice (linked s) 0x1830 72).base + 40#64) =
        readLimbs s.mem (s.rip + BitVec.ofNat 64 (orderRecordOffset + 40)) := by
      unfold readLimbs
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [nth 40 (by decide), nth 48 (by decide), nth 56 (by decide), nth 64 (by decide)]
      simp only [regionSlice, linked, orderRecordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [number]
    exact curve.orderOne
  have exponent : initialExp c = order - 2 := by
    have fit : 0x1958 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
    change (readLimbs c.mem (Crypto.P256.ModPow.X86_64.exponentInput c).base).value = order - 2
    rw [g.exponent, read_limbs_of_agreement s.mem c.mem _ (regionSlice_valid _ _ _ h.image.extent fit)
      (by decide : 32 ≤ 32) (fun p hit => fromImage p (regionSlice_inside _ _ _ h.image.extent fit p hit))]
    exact curve.orderExponent
  have reduced : initialBase c = localWord s u 736 := by
    change (readLimbs c.mem (Crypto.P256.ModPow.X86_64.input c).base).value = localWord s u 736
    rw [g.source]
    unfold localWord pointSlot
    congr 1
    have fit : 1656 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
    have disjoint := regionSlices_disjoint (stack s) 736 184 1656 32 h.stackRead.extent (by decide) fit
    exact read_limbs_of_agreement u.mem c.mem _ (regionSlice_valid _ _ _ h.stackRead.extent fit)
      (by decide : 32 ≤ 32) (fun p hit => callFrame p (fun onWork => disjoint p ⟨onWork,hit⟩))
  obtain ⟨t, events, run, pc', sp', live', bound, saved, value, effect, traced⟩ :=
    h.power_child past pc state.live state.stack state.orderPtr
      (by rw [modulus, inverse]; exact modulus_record) (by rw [reduced, modulus]; exact baseBound) one
  have target : Crypto.P256.ModPow.X86_64.destination c = pointSlot s 640 32 := g.output
  have frame (p : Val) (noWork : ¬ (inverseWork s).Contains p) (noDst : ¬ (pointSlot s 640 32).Contains p) :
      t.mem.read p = u.mem.read p := by
    apply Eq.trans (effect p ?_ ?_) (callFrame p noWork)
    · rw [g.frame]
      exact fun hit => noWork (frameInside p hit)
    · rwa [target]
  have sameReg (r : GPR) (nSp : r ≠ .rsp) (d : r ≠ .rdi) (l : r ≠ .rsi)
      (rt : r ≠ .rdx) (cfg : r ≠ .rcx) : c.regs.get r = u.regs.get r := by
    rw [show c.regs = _ from regs, Regs.get_set_ne _ _ _ _ nSp.symm]
    exact prepared.saved r d l rt cfg
  refine ⟨t, events, run, ⟨pc', ⟨sp'.trans state.stack, live', ?_, ?_, ?_, ?_⟩, ?_, frame⟩, bound, ⟨pc,state.stack,state.orderPtr,state.live,exponent,traced⟩⟩
  · exact (saved ⟨0, by decide⟩).trans ((sameReg .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.output)
  · exact (saved ⟨5, by decide⟩).trans ((sameReg .r15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.orderPtr)
  · intro p hit
    have fit : 1560 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
    exact (frame p (fun w => h.stackCode p ⟨workInside p w,hit⟩)
      (fun w => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent fit p w,hit⟩)).trans (state.stable p hit)
  · exact (saved ⟨1, by decide⟩).trans ((sameReg .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans state.verdict)
  · rw [modulus, reduced, exponent] at value
    exact (congrArg (fun p => (readLimbs t.mem p).value) (congrArg Region.base target).symm).trans value

theorem Entry.inverse_local {s u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s history u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 inverseSite.argumentOffset)
    (state : ScalarState s u) (baseBound : localWord s u 736 < order) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ InverseResult s u t ∧
      events.length ≤ (inverseSite.trace u).length + Crypto.P256.ModPow.X86_64.stepBound := by
  obtain ⟨t,events,replay,result,bound,_⟩ := h.inverse_local_observed curve past pc state baseBound
  exact ⟨t,events,replay,result,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
