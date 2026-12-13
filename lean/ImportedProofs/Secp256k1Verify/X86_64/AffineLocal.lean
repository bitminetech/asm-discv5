import ImportedProofs.Secp256k1Verify.X86_64.PointLocals

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointDouble (montgomeryPoint)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.X86_64 (pointAt ValueAt)
open Secp256k1PointAffine.X86_64 (fieldRecord exponentRecord callInput callOutput xValue yValue zValue outputPair)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

structure LocalAffine (s u t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x3db#64
  state : ScalarState s t
  check : ∀ r, 0 < r →
    decide (localWord s t 480 % order = r) = checkPoint r (affine (pointAt u.mem (pointSlot s 384 96).base))
  frame : ∀ p, ¬ (callWork s).Contains p → ¬ (pointSlot s 480 64).Contains p →
    t.mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

def AffineTrace (s u : Cpu) (auth : Authority) (events : List Event) : Prop :=
  PointCallAt s u .normalize ∧ AffineInnerTrace u auth events

theorem Entry.affine_local {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.normalize.argumentOffset)
    (state : ScalarState s u) (constants : FieldConstants s) (point : LocalPoint s u 384) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ LocalAffine s u t ∧
      events.length ≤ 3 + Discv5.Imported.Secp256k1PointAffine.X86_64.Bounds.maxSteps ∧ AffineTrace s u a events := by
  let c := Site.normalize.calledState u
  have view := h.call_view .normalize past pc state
  have g := point_affine_regions state.stack view.ready view.sp view.pc view.registers
  have fields := h.called_field view state constants
  have modAddr : (fieldRecord c).base = s.rip + 0x17c8#64 := by
    unfold fieldRecord
    rw [g.image]
    change s.rip + 0x11a0#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have expAddr : (exponentRecord c).base = s.rip + 0x1918#64 := by
    unfold exponentRecord
    rw [g.image]
    change s.rip + 0x11a0#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have around := h.called_point view 384 (by decide)
  have reduced := around.2.mpr point.reduced
  have values : AffineValues c := by
    constructor
    · rw [modAddr]
      exact fields.modulus
    · rw [modAddr, BitVec.add_assoc]
      exact congrArg BitVec.toNat fields.inverse
    · rw [modAddr, BitVec.add_assoc]
      exact fields.one
    · rw [expAddr]
      exact fields.exponent
    · rw [g.source]
      exact (value_at _ _).symm ▸ reduced.x
    · rw [g.source]
      exact (value_at _ _).symm ▸ reduced.y
    · rw [g.source]
      exact (value_at _ _).symm ▸ reduced.z
  obtain ⟨t, events, run, result, next, sp, saved, live, _, writable, bound, traced⟩ :=
    h.affine_child past pc state.live state.stack values
  have workFit : 0 + 920 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have stackIn := regionSlice_subset _ 608 304 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have callIn := regionSlice_subset _ 912 8 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have kept (p : Val) (awayWork : ¬ (callWork s).Contains p)
      (awayDest : ¬ (pointSlot s 480 64).Contains p) : t.mem.read p = u.mem.read p :=
    (writable p (by rw [g.stack]; exact fun j => awayWork (stackIn p j))
      (by rwa [g.result])).trans (view.cells p (fun j => awayWork (callIn p j)))
  have image (p : Val) (hit : (linked s).Contains p) : t.mem.read p = u.mem.read p :=
    kept p (fun w => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent workFit p w,hit⟩)
      (fun w => h.stackCode p ⟨regionSlice_inside _ 1400 64 h.stackRead.extent
        (by change _ ≤ 1808; decide) p w,hit⟩)
  refine ⟨t, events, run, ⟨next, h.restore_scalar_state view state sp live saved image, ?_, kept⟩, bound,⟨⟨pc,state.stack,state.live⟩,traced⟩⟩
  intro r positive
  have actual := congrArg Prod.fst result
  change (readLimbs t.mem (callOutput c).base).value =
    (Secp256k1PointAffine.affine (xValue c) (yValue c) (zValue c)).1 at actual
  rw [g.result] at actual
  change localWord s t 480 = _ at actual
  rw [actual, child_check _ _ _ _ positive]
  have formula : montgomeryPoint (xValue c) (yValue c) (zValue c) =
      pointAt c.mem (pointSlot s 384 96).base := by
    unfold xValue yValue zValue pointAt
    rw [g.source, value_at, value_at, value_at]
  rw [formula, around.1]

end Discv5.Imported.Secp256k1Verify.X86_64
