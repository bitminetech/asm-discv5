import ImportedProofs.Secp256k1Verify.X86_64.PointLocals

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open Secp256k1PointDouble (prime Valid)
open Secp256k1PointAdd (Adds affine)
open Secp256k1PointAdd.X86_64 (ValueAt pointAt Input inputPoint outputPoint)
open Secp256k1PointMul.X86_64 (Reduced)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

structure LocalPointSum (s u t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x3c6#64
  state : ScalarState s t
  output : LocalPoint s t 384
  value : Adds (pointAt u.mem (pointSlot s 192 96).base) (pointAt u.mem (pointSlot s 288 96).base)
    (pointAt t.mem (pointSlot s 384 96).base)
  frame : ∀ p, ¬ (callWork s).Contains p → ¬ (pointSlot s 384 96).Contains p →
    t.mem.read p = u.mem.read p

attribute [local irreducible] Site.calledState Site.preparedState

def PointAddTrace (s u out : Cpu) (events : List Event) : Prop :=
  PointCallAt s u .sum ∧
    ∃ (inv : Secp256k1PointAdd.X86_64.Invocation (sumBase s)) (inside : List Event),
      inv.cpu = Site.sum.calledState u ∧ Secp256k1PointAdd.X86_64.SerialEffect inv inside out ∧
      events = Site.sum.trace u ++ inside

theorem Entry.point_add_local {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.sum.argumentOffset)
    (state : ScalarState s u) (align : s.rip.toNat % 8 = 0) (constants : FieldConstants s)
    (first : LocalPoint s u 192) (second : LocalPoint s u 288) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ LocalPointSum s u t ∧
      events.length = 4 + Secp256k1PointAdd.X86_64.instructionCount ∧ PointAddTrace s u t events := by
  let c := Site.sum.calledState u
  have view := h.call_view .sum past pc state
  have g := point_add_regions state.stack view.ready view.sp view.registers
  have fields := h.called_field view state constants
  have modAddr : (Secp256k1PointAdd.X86_64.modulus (sumBase s)).base = s.rip + 0x17c8#64 := by
    unfold Secp256k1PointAdd.X86_64.modulus sumBase
    change s.rip + 0x8c0#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have b3Addr : (Secp256k1PointAdd.X86_64.b3 (sumBase s)).base = s.rip + 0x18d8#64 := by
    unfold Secp256k1PointAdd.X86_64.b3 sumBase
    change s.rip + 0x8c0#64 + _ = _
    rw [BitVec.add_assoc]
    rfl
  have points (i : Secp256k1PointAdd.X86_64.Input) : LocalPoint s u (192 + i.offset) := by cases i <;> assumption
  have same (i : Secp256k1PointAdd.X86_64.Input) := h.called_point view (192 + i.offset) (by cases i <;> decide)
  have vals (i : Secp256k1PointAdd.X86_64.Input) : Reduced c.mem (Secp256k1PointAdd.X86_64.source c i).base := by
    rw [g.source i]
    exact (same i).2.mpr (points i).reduced
  have known : PointAddValues (sumBase s) c := by
    constructor
    · rw [modAddr]
      exact (value_at _ _).trans fields.modulus
    · rw [modAddr, BitVec.add_assoc]
      exact fields.inverse
    · rw [b3Addr]
      exact (value_at _ _).trans fields.tripleB
    · exact fun i => (vals i).x
    · exact fun i => (vals i).y
    · exact fun i => (vals i).z
    · intro i
      rw [g.source i]
      change Valid (pointAt (Site.sum.calledState u).mem (pointSlot s (192 + i.offset) 96).base)
      rw [(same i).1]
      exact (points i).valid
  obtain ⟨t, events, run, next, sp, count, inv, inside, cpu, result, traceEq⟩ :=
    h.point_add_child past pc state.live state.stack align known
  have returned := result.returned
  have writable := result.frame
  have reduced : Reduced t.mem (Secp256k1PointAdd.X86_64.destination inv.cpu).base :=
    ⟨result.output.reducedX, result.output.reducedY, result.output.reducedZ⟩
  have value := result.output.adds
  unfold inputPoint outputPoint at value
  rw [cpu] at returned writable reduced value
  rw [g.result] at reduced value
  rw [g.source .first, g.source .second, (same .first).1, (same .second).1] at value
  have workFit : 0 + 920 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have stackIn := regionSlice_subset _ 352 560 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have callIn := regionSlice_subset _ 912 8 0 920 h.stackRead.extent (by decide) (by decide) workFit
  have kept (p : Val) (awayWork : ¬ (callWork s).Contains p)
      (awayDest : ¬ (pointSlot s 384 96).Contains p) : t.mem.read p = u.mem.read p :=
    (writable p (by rw [g.stack]; exact fun j => awayWork (stackIn p j))
      (by rwa [g.result])).trans (view.cells p (fun j => awayWork (callIn p j)))
  have image (p : Val) (hit : (linked s).Contains p) : t.mem.read p = u.mem.read p :=
    kept p (fun w => h.stackCode p ⟨regionSlice_inside _ _ _ h.stackRead.extent workFit p w,hit⟩)
      (fun w => h.stackCode p ⟨regionSlice_inside _ 1304 96 h.stackRead.extent
        (by change _ ≤ 1808; decide) p w,hit⟩)
  exact ⟨t, events, run, ⟨next, h.restore_scalar_state view state sp returned.live returned.saved image,
    ⟨reduced, value.1⟩, value, kept⟩, count,⟨⟨pc,state.stack,state.live⟩,inv,inside,cpu,result,traceEq⟩⟩

end Discv5.Imported.Secp256k1Verify.X86_64
