import ImportedProofs.Secp256k1PointMul.X86_64.Initialize
import ImportedProofs.Secp256k1PointMul.X86_64.RoundCalls
import ImportedProofs.Secp256k1PointMul.X86_64.MaskReplay
import ImportedProofs.Secp256k1PointMul.X86_64.SelectionReplay
import ImportedProofs.Secp256k1PointMul.X86_64.Latch
import ImportedProofs.Secp256k1PointMul.X86_64.Exit

namespace Discv5.Imported.Secp256k1PointMul.X86_64

set_option maxRecDepth 16000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Secp256k1PointDouble (Valid prime montgomeryPoint)
open Secp256k1PointAdd.X86_64 (read_value_agree)

def iterationCount : Nat := 3 + Secp256k1PointDouble.X86_64.instructionCount +
  (4 + Secp256k1PointAdd.X86_64.instructionCount) + 8 + 12 * 9 + 2

structure RoundState {base : Val} (inv : Invocation base) (s : Cpu) (remaining : Nat) : Prop where
  pc : s.rip = base + (if remaining = 0 then 0x17a#64 else 0x11e#64)
  live : s.ms = none
  active : s.regs.get .rsp = coreSP inv.cpu
  output : s.regs.get .rbx = (destination inv.cpu).base
  scalar : s.regs.get .rbp = (scalar inv.cpu).base
  counter : s.regs.get .r12 = BitVec.ofNat 64 (remaining - 1) ∨ remaining = 0
  shared : Shared inv s
  readonly : ∀ p, ¬(stack inv.cpu).Contains p → s.mem.read p = inv.cpu.mem.read p
  saved : ∀ p, (spill inv.cpu).Contains p → s.mem.read p = (pushedMemory inv.cpu 6).read p
  sourceReduced : Reduced s.mem (localRegion inv.cpu .base).base
  sourcePoint : pointAt s.mem (localRegion inv.cpu .base).base = pointAt inv.cpu.mem (source inv.cpu).base
  accumulatorReduced : Reduced s.mem (localRegion inv.cpu .accumulator).base
  accumulatorPoint : Accumulates (pointAt inv.cpu.mem (source inv.cpu).base)
    (scalarAt inv.cpu / 2^remaining) (pointAt s.mem (localRegion inv.cpu .accumulator).base)

private theorem value3 {m n : Mem} {r : Region} (valid : r.Valid) (width : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.read p = n.read p) :
    ValueAt m r.base = ValueAt n r.base ∧
    ValueAt m (r.base + 32#64) = ValueAt n (r.base + 32#64) ∧
    ValueAt m (r.base + 64#64) = ValueAt n (r.base + 64#64) := by
  have first := read_value_agree valid 0 (by omega) same
  rw [BitVec.add_zero] at first
  exact ⟨first, read_value_agree valid 32 (by omega) same, read_value_agree valid 64 (by omega) same⟩

theorem reduced_equal {m n : Mem} {r : Region} (valid : r.Valid) (width : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.read p = n.read p) (reduced : Reduced n r.base) : Reduced m r.base := by
  obtain ⟨x,y,z⟩ := value3 valid width same
  exact ⟨x.symm ▸ reduced.x, y.symm ▸ reduced.y, z.symm ▸ reduced.z⟩

theorem point_equal {m n : Mem} {r : Region} (valid : r.Valid) (width : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.read p = n.read p) : pointAt m r.base = pointAt n r.base := by
  obtain ⟨x,y,z⟩ := value3 valid width same
  change montgomeryPoint (ValueAt m r.base) (ValueAt m (r.base+32#64)) (ValueAt m (r.base+64#64)) =
    montgomeryPoint (ValueAt n r.base) (ValueAt n (r.base+32#64)) (ValueAt n (r.base+64#64))
  rw [x,y,z]

theorem child_local_frame {base : Val} {inv : Invocation base} {s t : Cpu} {pc : Val} {bytes : Nat}
    {changed stable : Local} (run : ChildReturn inv s t pc bytes changed) (fits : bytes ≤ 560)
    (different : changed ≠ stable) (p : Val) (hp : (localRegion inv.cpu stable).Contains p) :
    t.mem.read p = s.mem.read p :=
  run.memory p (fun hn => nested_disjoint_local inv.stackValid fits stable p ⟨hn,hp⟩)
    (fun hl => local_disjoint_link inv.stackValid stable p ⟨hp,hl⟩)
    (fun hc => local_disjoint inv.stackValid different p ⟨hc,hp⟩)

theorem child_saved_frame {base : Val} {inv : Invocation base} {s t : Cpu} {pc : Val} {bytes : Nat}
    {changed : Local} (run : ChildReturn inv s t pc bytes changed) (fits : bytes ≤ 560)
    (p : Val) (hp : (spill inv.cpu).Contains p) : t.mem.read p = s.mem.read p := by
  have nestedApart : (nested inv.cpu bytes).Disjoint (spill inv.cpu) :=
    regionSlices_disjoint _ _ _ _ _ inv.stackValid (by omega) (by decide : 864 + 48 ≤ 912)
  have linkApart : (childLink inv.cpu).Disjoint (spill inv.cpu) :=
    regionSlices_disjoint _ _ _ _ _ inv.stackValid (by decide : 560 + 8 ≤ 864) (by decide : 864 + 48 ≤ 912)
  exact run.memory p (fun hn => nestedApart p ⟨hn,hp⟩)
    (fun hl => linkApart p ⟨hl,hp⟩) (fun hc => spill_disjoint_local inv.stackValid changed p ⟨hc,hp⟩)

theorem child_outer_frame {base : Val} {inv : Invocation base} {s t : Cpu} {pc : Val} {bytes : Nat}
    {changed : Local} (run : ChildReturn inv s t pc bytes changed) (fits : bytes ≤ 560)
    (p : Val) (hp : ¬(stack inv.cpu).Contains p) : t.mem.read p = s.mem.read p :=
  run.memory p (fun hn => hp (nested_inside inv.stackValid fits p hn))
    (fun hl => hp (childLink_inside inv.stackValid p hl)) (fun hc => hp (local_inside inv.stackValid changed p hc))

private theorem target_canonical {base : Val} (inv : Invocation base) (off : Nat) (hi : off < 502) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  ((inv.code .wrapper).code off (image_extent ▸ hi)).1

structure RoundTrace {base : Val} (inv : Invocation base) (s : Cpu) (i : Fin 256)
    (events : List Event) : Prop where
  path : ∃ d a ed ea,
    DoubleTrace inv s d ed ∧ AddTrace inv d a ea ∧
    d.rip = base + 0x129#64 ∧ d.regs.get .rsp = coreSP inv.cpu ∧ d.ms = none ∧
    a.rip = base + 0x13e#64 ∧ a.regs.get .r12 = BitVec.ofNat 64 i.val ∧
    a.regs.get .rbp = (scalar inv.cpu).base ∧ a.ms = none ∧
    let masked := execute maskCode a
    let picked := selectPrefix masked 12
    SelectInput base masked ((scalarAt inv.cpu).testBit i.val) ∧
    masked.regs.get .rsp = coreSP inv.cpu ∧ picked.rip = base + 0x175#64 ∧
    picked.regs.get .r12 = BitVec.ofNat 64 i.val ∧ (execute roundLatchCode picked).ms = none ∧
    events = ed ++ ea ++ wrapperEvents maskCode a ++ selectEvents masked 12 ++ wrapperEvents roundLatchCode picked

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem run_round {base : Val} (inv : Invocation base) {s : Cpu} (i : Fin 256)
    (before : RoundState inv s (i.val + 1)) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = iterationCount ∧ RoundState inv t i.val ∧ RoundTrace inv s i events := by
  have pc : s.rip = base + 0x11e#64 := by simpa using before.pc
  have index : s.regs.get .r12 = BitVec.ofNat 64 i.val := by
    rcases before.counter with h | h
    · exact h
    · omega
  obtain ⟨ed, d, rd, dCount, double, doubleLaw, dTrace⟩ := round_double before.live pc before.active before.shared
    before.accumulatorReduced before.accumulatorPoint.1
  have dBase := child_local_frame double (by decide) (by decide : Local.accumulator ≠ .base)
  have dBasePoint := (point_equal (local_valid inv.stackValid .base) rfl dBase).trans before.sourcePoint
  have dBaseReduced := reduced_equal (local_valid inv.stackValid .base) rfl dBase before.sourceReduced
  obtain ⟨ea, a, ra, aCount, add, addLaw, aTrace⟩ := round_add double.live double.pc double.active double.shared
    (by intro arg; cases arg; exact double.reduced; exact dBaseReduced)
    (by intro arg; cases arg; exact doubleLaw.1; exact dBasePoint.symm ▸ inv.point)
  have aBase := child_local_frame add (by decide) (by decide : Local.candidate ≠ .base)
  have aAcc := child_local_frame add (by decide) (by decide : Local.candidate ≠ .accumulator)
  have aRegs (j : Fin 6) : a.regs.get (savedReg j) = s.regs.get (savedReg j) :=
    (add.saved j).trans (double.saved j)
  have aOut : a.regs.get .rbx = (destination inv.cpu).base := (aRegs 0).trans before.output
  have aScalar : a.regs.get .rbp = (scalar inv.cpu).base := (aRegs 1).trans before.scalar
  have aIndex : a.regs.get .r12 = BitVec.ofNat 64 i.val := (aRegs 2).trans index
  have aFrame (p : Val) (h : ¬(stack inv.cpu).Contains p) : a.mem.read p = s.mem.read p :=
    (child_outer_frame add (by decide) p h).trans (child_outer_frame double (by decide) p h)
  obtain ⟨mask, maskRun⟩ := execute_mask add.pc add.live add.shared i aIndex aScalar
    (fun p hp => (aFrame p (fun onStack => inv.stackScalar p ⟨onStack,hp⟩)).trans
      (before.readonly p (fun onStack => inv.stackScalar p ⟨onStack,hp⟩)))
  let masked := execute maskCode a
  let bit := (scalarAt inv.cpu).testBit i.val
  have mSP : masked.regs.get .rsp = coreSP inv.cpu :=
    (mask.saved .rsp (by decide) (by decide)).trans add.active
  have mPC : masked.rip = base + 0x158#64 := by
    rw [show masked.rip = _ from mask.pc, add.pc, BitVec.add_assoc]
    rfl
  have ready : SelectInput base masked bit :=
    ⟨mask.live, mPC, mask.index, mask.mask, target_canonical inv 0x158 (by decide)⟩
  have sRun := selection_replay inv ready mSP (add.shared.progress maskRun |>.image .wrapper) 12 (by decide)
  let picked := selectPrefix masked 12
  have selected := selectPrefix_effect ready 12 (by decide)
  have latchPC : picked.rip = base + 0x175#64 := by
    exact selected.pc
  have atIndex : picked.regs.get .r12 = BitVec.ofNat 64 i.val :=
    ((selected.retained .r12 (by decide) (by decide) (by decide)).trans (mask.saved .r12 (by decide) (by decide))).trans aIndex
  let out := execute roundLatchCode picked
  obtain ⟨endPC, endCounter, endMem, endLive, endReg⟩ :=
    round_latch_effect i selected.live latchPC atIndex (target_canonical inv 0x11e (by decide))
  have lRights : WrapperGrants inv.authority roundLatchCode picked :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have lRun := fragment_replay round_latch_decodes latchPC
    ((add.shared.progress maskRun |>.progress sRun).image .wrapper) (inv.code .wrapper) lRights endLive
  have run := ((((rd.append ra).append maskRun).append sRun).append lRun)
  have accAt : (localRegion inv.cpu .accumulator).base = masked.regs.get .rsp := by
    rw [mSP, local_base]
    simp [Local.offset]
  have candidateAt : (localRegion inv.cpu .candidate).base = masked.regs.get .rsp + 96#64 := by
    rw [mSP, local_base]
    rfl
  have localFrame (p : Val) (hp : ¬(localRegion inv.cpu .accumulator).Contains p) :
      out.mem.read p = a.mem.read p := by
    rw [show out.mem = picked.mem from endMem,
      selection_frame ready (local_valid inv.stackValid .accumulator) rfl accAt p hp, mask.memory]
  have value (j : Fin 3) :
      ValueAt out.mem ((localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (32*j.val)) =
      ValueAt a.mem ((if bit then (localRegion inv.cpu .candidate).base else (localRegion inv.cpu .accumulator).base) +
        BitVec.ofNat 64 (32*j.val)) := by
    rw [show out.mem = picked.mem from endMem, accAt, selection_value ready,
      mask.memory, candidateAt]
    cases bit
    · simp
    · simp only [if_true]
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32*j.val))]
  have vx := value 0
  have vy := value 1
  have vz := value 2
  simp only [show (0 : Fin 3).val = 0 from rfl, Nat.mul_zero,
    BitVec.add_zero] at vx
  have reducedPicked : Reduced a.mem
      (if bit then (localRegion inv.cpu .candidate).base else (localRegion inv.cpu .accumulator).base) := by
    cases bit
    · exact reduced_equal (local_valid inv.stackValid .accumulator) rfl aAcc double.reduced
    · exact add.reduced
  have chosenReduced : Reduced out.mem (localRegion inv.cpu .accumulator).base :=
    ⟨vx.symm ▸ reducedPicked.x, vy.symm ▸ reducedPicked.y, vz.symm ▸ reducedPicked.z⟩
  have chosenPoint : pointAt out.mem (localRegion inv.cpu .accumulator).base =
      (if bit then pointAt a.mem (localRegion inv.cpu .candidate).base
       else pointAt d.mem (localRegion inv.cpu .accumulator).base) := by
    change montgomeryPoint (ValueAt out.mem (localRegion inv.cpu .accumulator).base)
      (ValueAt out.mem ((localRegion inv.cpu .accumulator).base + 32#64))
      (ValueAt out.mem ((localRegion inv.cpu .accumulator).base + 64#64)) = _
    rw [vx, show ValueAt out.mem ((localRegion inv.cpu .accumulator).base + 32#64) = _ from vy,
      show ValueAt out.mem ((localRegion inv.cpu .accumulator).base + 64#64) = _ from vz]
    cases bit
    · exact point_equal (local_valid inv.stackValid .accumulator) rfl aAcc
    · rfl
  have resultBase (p : Val) (hp : (localRegion inv.cpu .base).Contains p) :
      out.mem.read p = s.mem.read p :=
    (localFrame p (fun h => local_disjoint inv.stackValid (by decide : Local.accumulator ≠ .base) p ⟨h,hp⟩)).trans
      ((aBase p hp).trans (dBase p hp))
  have resultReg (r : GPR) (a12 : r ≠ .r12) (dx : r ≠ .rdx) (si : r ≠ .rsi)
      (cx : r ≠ .rcx) (ax : r ≠ .rax) : out.regs.get r = a.regs.get r :=
    ((endReg r a12).trans (selected.retained r dx si cx)).trans (mask.saved r ax cx)
  refine ⟨_, out, run, ?_, ⟨?_, endLive, (resultReg .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans add.active,
    (resultReg .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans aOut,
    (resultReg .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans aScalar,
    ?_, before.shared.progress run, ?_, ?_,
    reduced_equal (local_valid inv.stackValid .base) rfl resultBase before.sourceReduced,
    (point_equal (local_valid inv.stackValid .base) rfl resultBase).trans before.sourcePoint, chosenReduced, ?_⟩,
    ⟨d, a, ed, ea, dTrace, aTrace, double.pc, double.active, double.live, add.pc, aIndex, aScalar, add.live,
      ready, mSP, latchPC, atIndex, endLive, rfl⟩⟩
  · simp only [List.length_append, dCount, aCount, wrapperEvents_length, selectEvents_length, iterationCount]
    rfl
  · by_cases more : i.val = 0 <;> simpa [more, show 0 < i.val ↔ i.val ≠ 0 by omega] using endPC
  · by_cases more : i.val = 0
    · exact Or.inr more
    · left
      rw [endCounter, atIndex, BitVec.sub_eq_add_neg]
      have eq : i.val = (i.val - 1) + 1 := by omega
      have convert : BitVec.ofNat 64 i.val = BitVec.ofNat 64 (i.val - 1) + 1#64 := by
        rw [← BitVec.ofNat_add, ← eq]
      rw [convert, BitVec.add_assoc]
      exact BitVec.add_zero _
  · intro p hp
    exact (localFrame p (fun h => hp (local_inside inv.stackValid _ p h))).trans
      ((aFrame p hp).trans (before.readonly p hp))
  · intro p hp
    exact (localFrame p (fun h => spill_disjoint_local inv.stackValid _ p ⟨h,hp⟩)).trans
      ((child_saved_frame add (by decide) p hp).trans
        ((child_saved_frame double (by decide) p hp).trans (before.saved p hp)))
  · rw [chosenPoint]
    rw [dBasePoint] at addLaw
    have result := before.accumulatorPoint.step doubleLaw addLaw bit
    rw [← scalar_prefix_step (scalarAt inv.cpu) i.val]
    exact result

end Discv5.Imported.Secp256k1PointMul.X86_64
