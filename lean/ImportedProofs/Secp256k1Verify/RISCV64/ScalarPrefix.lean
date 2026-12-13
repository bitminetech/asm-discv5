import ImportedProofs.Secp256k1Verify.RISCV64.ScalarFrames

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (nativeFieldCode)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

attribute [local irreducible] scalarCost inverseCost Site.calledState Site.mulAfter Site.mulTrace

structure ProductTrace (s u : CPU) (site : Site) (events : List (List Access)) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset
  sp : u.reg 2 = s.reg 2 - 944#64
  orderPtr : u.reg 25 = s.pc + 0x1820#64
  exactTrace : events = site.mulTrace u

def InversePrefixTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ v first second, ProductTrace s u .encodeS first ∧ InverseTrace s v second ∧ events = first ++ second

theorem CallableEntry.scalarProduct {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u) (site : Site) (mul : site.child = .mul)
    (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset)
    (left : localWord s u site.operand < order) (right : localWord s u site.other < order) :
    ∃ out events, Replay (images s.pc) u events out ∧ LocalResult s u out site ∧ events.length = scalarCost ∧
      ProductTrace s u site events := by
  have pair := h.geometry.modular_local curve site mul past pc state left right
  exact ⟨_, _, pair.1, pair.2, site.mul_length mul u, ⟨pc,state.stack,state.orderPtr,rfl⟩⟩

theorem CallableEntry.prepareInverse {s u : CPU} {history : List (List Access)}
    (h : CallableEntry s) (curve : CurveConstants s)
    (past : Replay (images s.pc) s history u) (state : ScalarState s u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 Site.encodeS.argumentOffset)
    {r sig hash : Nat} (input : ScalarInputs s u r sig hash) (sigBound : sig < order) :
    ∃ t events, Replay (images s.pc) u events t ∧
      t.pc = s.pc + BitVec.ofNat 64 Site.encodeHash.argumentOffset ∧ ScalarState s t ∧ ScalarInputs s t r sig hash ∧
      localWord s t 640 = Crypto.P256.ModPow.referenceValue order (encodeMont order sig) (order - 2) ∧
      (∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p) ∧ events.length ≤ scalarCost + inverseCost ∧ InversePrefixTrace s u events := by
  have sFit : localWord s u Site.encodeS.operand < order := by
    change localWord s u 576 < order
    rw [input.sig]
    exact sigBound
  have r2 : localWord s u Site.encodeS.other < order := by
    change localWord s u 800 < order
    rw [input.radix]
    decide
  obtain ⟨mid, first, progress, encoded, cnt, observedFirst⟩ := h.scalarProduct curve past state .encodeS rfl pc sFit r2
  have encodedValue : localWord s mid 736 = encodeMont order sig := by
    have result : localWord s mid 736 = Crypto.P256.ModMul.referenceValue order
        (localWord s u 576) (localWord s u 800) := encoded.value
    rw [result, input.sig, input.radix, encode_mul_each _ sigBound]
  have reduced : localWord s mid 736 < order := by rw [encodedValue]; exact encode_lt sig
  obtain ⟨t, second, inverseRun, returned, powerCnt, observedSecond⟩ :=
    h.inverse_local_observed curve (past.append progress) encoded.pc encoded.state reduced
  refine ⟨t, first ++ second, progress.append inverseRun, returned.pc, returned.state,
    input.transport ?_, ?_, ?_, ?_, ⟨mid, first, second, observedFirst, observedSecond, rfl⟩⟩
  · intro off member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact
      (returned.keeps h.geometry _ (by decide) (by decide)).trans (encoded.keeps h.geometry _ (by decide) (by decide))
  · rw [returned.value, encodedValue]
  · intro p work dest
    exact (returned.scalar_frame h.geometry p work dest).trans
      (encoded.scalar_frame h.geometry (by decide) p work dest)
  · rw [inverse_length] at powerCnt
    rw [List.length_append, cnt]
    exact Nat.add_le_add_left powerCnt _


end Discv5.Imported.Secp256k1Verify.RISCV64
