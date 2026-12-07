import Proofs.Discv5NodeRemoveRISCV64Layout

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (slotAddress slots slotSize resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index promoted promoteStores stores)
open Discv5.Model.NodeRemove.ARM64 (slotInside)

set_option maxRecDepth 20000

def prefixTrace (s : Machine) : List Observation :=
  [observationAt (pc s) (siteAt 0) (some (.read (removed s + 104) 1)),
   observationAt (pc s) (siteAt 1) (some (.read (removed s + 105) 1)),
   observationAt (pc s) (siteAt 2) (some (.write (removed s + 104) 1))] ++ noAccess (pc s) [3, 4]

def scanStartTrace (base context : Address) : List Observation :=
  [observationAt base (siteAt 5) (some (.read (context + 8) 8))] ++ noAccess base [6, 7, 8, 9, 10]

def finishTrace (base context : Address) (winner : Option Address) : List Observation :=
  noAccess base [24] ++
    (match winner with
    | none => []
    | some a => noAccess base [25] ++
      [observationAt base (siteAt 26) (some (.write (a + 104) 1)),
       observationAt base (siteAt 27) (some (.write (a + 106) 1)),
       observationAt base (siteAt 28) (some (.write (a + 107) 1)),
       observationAt base (siteAt 29) (some (.read (context + 24) 8)),
       observationAt base (siteAt 30) (some (.write (a + 128) 8))]) ++ noAccess base [31]

theorem initialMarker_eq {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i) :
    initialMarker place s = (inputData place s i).marker := by
  change (place.mapping s).byteAt (removed s + 104#64) =
    (place.mapping s).byteAt (slotAddress (tableBase (place.mapping s) s) i + 104#64)
  rw [entry.selected]

theorem initialBucket_eq {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i) :
    initialBucket place s = (inputData place s i).bucket := by
  change (place.mapping s).byteAt (removed s + 105#64) =
    (place.mapping s).byteAt (slotAddress (tableBase (place.mapping s) s) i + 105#64)
  rw [entry.selected]

theorem mappedContext {place : Placement} {s t : Machine} {i off : Nat} (entry : CallEntry place s i)
    (stable : Stable place (tableRegion place s) s t) (within : off + 8 ≤ 32) :
    mappedBytes (place.mapping t) (scratch s + BitVec.ofNat 64 off) 8 =
      mappedBytes (place.mapping s) (scratch s + BitVec.ofNat 64 off) 8 := by
  apply mappedBytes_congr_at
  intro j hj
  have span := contextSpan entry within j hj
  have retained := stable.2 _ (entry.env.platform.protectedBacking _ (.inr span))
  change (t.mem[(place.backing _).toNat]?).getD 0 = _
  rw [retained]
  rfl

set_option maxHeartbeats 3500000 in
theorem prologue {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i) :
    ∃ t, FramedReplay place (tableRegion place s) (pc s) s (prefixTrace s) t ∧
      Cursor place (tableRegion place s) s (pc s) (if initialMarker place s = 1#8 then 5 else 31) t ∧
      t.mem = (clear place s).mem ∧
      t.regs.get? .x6 = some ((initialBucket place s).zeroExtend 64) := by
  let base := pc s
  let table := tableRegion place s
  have here : s.regs.get? .PC = some (sitePC base 0) := by
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.start
  have start : Cursor place table s base 0 s :=
    ⟨here, Preserves.refl s, RAMFrame.refl _ s⟩
  have marker : authorizes (contextRegion s) table (removed s + 104#64) 1 := by
    rw [entry.selected]
    exact (tableLease entry).marker _ entry.inside
  have label : authorizes (contextRegion s) table (removed s + 105#64) 1 := by
    rw [entry.selected]
    exact (tableLease entry).bucket _ entry.inside
  have clearGranted : table.Contains (removed s + 104#64) := by
    rw [entry.selected]
    exact slotInside entry.tableValid entry.inside (by decide)
  have p0 := write0 entry.env start (removed s) entry.removedReg marker
  let a := writeAdvanced base 0 s .x5 ((initialMarker place s).zeroExtend 64)
  have sa : Cursor place table s base 1 a := p0.2
  have a11 : a.regs.get? .x11 = some (removed s) :=
    (written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.removedReg
  have p1 := write1 entry.env sa (removed s) a11 label
  let b := writeAdvanced base 1 a .x6 ((initialBucket place s).zeroExtend 64)
  have sb : Cursor place table s base 2 b := p1.2
  have b11 : b.regs.get? .x11 = some (removed s) :=
    (written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans a11
  have p2 := store2 entry.env sb (removed s) b11 clearGranted
  let c := storedByte place base 2 b (removed s + 104#64) 0
  have sc : Cursor place table s base 3 c := p2.2
  have p3 := write3 entry.env sc
  let d := writeAdvanced base 3 c .x17 1#64
  have sd : Cursor place table s base 4 d := p3.2
  have d5 : d.regs.get? .x5 = some ((initialMarker place s).zeroExtend 64) :=
    (written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((storedByte_read _ _ _ _ _ (by decide) (by decide)).trans
        ((written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (written_read_next _ _ _ _ _ (by decide))))
  have d17 : d.regs.get? .x17 = some (1#64) := written_read_next _ _ _ _ _ (by decide)
  have p4 := branch4 entry.env sd _ d5 _ d17
  have d6 : d.regs.get? .x6 = some ((initialBucket place s).zeroExtend 64) :=
    (written_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((storedByte_read _ _ _ _ _ (by decide) (by decide)).trans
        (written_read_next _ _ _ _ _ (by decide)))
  by_cases member : initialMarker place s = 1#8
  · have eq : (initialMarker place s).zeroExtend 64 = 1#64 := (byte_extend_eq _ 1).2 member
    simp only [eq, ne_self_iff_false, if_false] at p4
    let t := advanced base 4 d
    exact ⟨t, p0.1.trans (p1.1.trans (p2.1.trans (p3.1.trans p4.1))),
      by simpa only [member, if_true] using p4.2, rfl,
      (advanced_read _ _ _ _ (by decide) (by decide)).trans d6⟩
  · have ne : (initialMarker place s).zeroExtend 64 ≠ 1#64 := fun eq => member ((byte_extend_eq _ 1).1 eq)
    simp only [if_pos ne] at p4
    let t := branchTo base 4 d (sitePC base 31)
    exact ⟨t, p0.1.trans (p1.1.trans (p2.1.trans (p3.1.trans p4.1))),
      by simpa only [member, if_false] using p4.2, rfl,
      (branched_read _ _ _ _ _ (by decide) (by decide)).trans d6⟩

set_option linter.unusedSimpArgs false in
theorem enter_scan {place : Placement} {s p : Machine} {i : Nat} (entry : CallEntry place s i)
    (start : Cursor place (tableRegion place s) s (pc s) 5 p)
    (reg : p.regs.get? .x6 = some ((initialBucket place s).zeroExtend 64)) :
    ∃ q, FramedReplay place (tableRegion place s) (pc s) p (scanStartTrace (pc s) (scratch s)) q ∧
      Cursor place (tableRegion place s) s (pc s) 11 q ∧ q.mem = p.mem ∧
      RoundRegs q (tableBase (place.mapping s) s) (initialBucket place s) 0 none := by
  let base := pc s
  let statePointer := mappedBytes (place.mapping s) (scratch s + 8#64) 8
  have context := (start.frame.1.registers .x10 rfl).trans entry.contextReg
  have p5 := write5 entry.env start (scratch s) context
    (.inl (contextSpan entry (off := 8) (by decide))) (add_aligned _ 8 entry.contextAligned (by decide))
  have bytes : mappedBytes (place.mapping p) (scratch s + 8#64) 8 = statePointer :=
    mappedContext entry start.frame (off := 8) (by decide)
  simp only [bytes] at p5
  let a := writeAdvanced base 5 p .x7 statePointer
  have sa : Cursor place (tableRegion place s) s base 6 a := p5.2
  have p6 := write6 entry.env sa
  let b := writeAdvanced base 6 a .x17 4096#64
  have sb : Cursor place (tableRegion place s) s base 7 b := p6.2
  have p7 := write7 entry.env sb (4096#64) (written_read_next _ _ _ _ _ (by decide))
  let c := writeAdvanced base 7 b .x17 2096#64
  have sc : Cursor place (tableRegion place s) s base 8 c := p7.2
  have c7 : c.regs.get? .x7 = some statePointer := by
    simp [c, b, a, written_read_other, written_read_next]
  have c17 : c.regs.get? .x17 = some (2096#64) := written_read_next _ _ _ _ _ (by decide)
  have p8 := write8 entry.env sc statePointer c7 _ c17
  let d := writeAdvanced base 8 c .x7 (statePointer + 2096#64)
  have sd : Cursor place (tableRegion place s) s base 9 d := p8.2
  have p9 := write9 entry.env sd
  let e := writeAdvanced base 9 d .x28 442#64
  have se : Cursor place (tableRegion place s) s base 10 e := p9.2
  have p10 := write10 entry.env se
  exact ⟨_, p5.1.trans (p6.1.trans (p7.1.trans (p8.1.trans (p9.1.trans p10.1)))),
    p10.2, rfl, by
      constructor <;>
        simp [e, d, c, b, a, written_read_other, written_read_next, tableBase, statePointer,
          scratchRead, slotAddress, slotSize, slots, resultAddress] <;> exact reg⟩

end Discv5.Model.NodeRemove.RISCV64
