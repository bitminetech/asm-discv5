import Proofs.Discv5IPFitsARM64LoopStart

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.ENREndpoint.ARM64 (read64_same)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def eligible (s : State) (i : Nat) : Bool :=
  (slot s i).active && (slot s i).pointer != s.readReg64 .x3 &&
    (slot s i).endpoint.family == (candidate s).family

theorem LoopArgs.keep {initial s t : State} {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (regs : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 27 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    LoopArgs initial t i counts := by
  refine ⟨⟨(regs 19 (by decide) (by decide)).trans args.args.candidate,
    (regs 20 (by decide) (by decide)).trans args.args.bucket,
    (regs 21 (by decide) (by decide)).trans args.args.excluded,
    (regs 27 (by decide) (by decide)).trans args.args.base⟩,
    (regs 22 (by decide) (by decide)).trans args.pointer,
    (regs 23 (by decide) (by decide)).trans args.count,
    (regs 24 (by decide) (by decide)).trans args.tableCount,
    (regs 25 (by decide) (by decide)).trans args.bucketCount, ?_⟩
  rw [regs 26 (by decide) (by decide)]
  exact args.bits

theorem LoopArgs.scratch {initial s : State} {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (dst : BitVec 5) (v pc : Address) (low : dst.toNat < 19) : LoopArgs initial (writeAt s dst v pc) i counts :=
  args.keep (fun r lo _ => write_other _ _ _ _ _ (by intro eq; rw [eq] at lo; omega))

theorem slot_tag {s : State} (entry : Entry s) {i off : Nat} (listed : i < slots) (fit : off + 1 ≤ stride) :
    (spilled s).read8 (slotBase s i + BitVec.ofNat 64 off) =
      s.mem.read8 (slotBase s i + BitVec.ofNat 64 off) := by
  have same := slot_footprint entry (i := i) (off := off) (width := 1) listed fit 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
  unfold Memory.read8
  rw [same]

theorem slot_family {s : State} (entry : Entry s) {i : Nat} (listed : i < slots) :
    (spilled s).read64 (slotBase s i + 0x50#64) = (slot s i).endpoint.family := by
  change (spilled s).read64 (slotBase s i + BitVec.ofNat 64 80) =
    s.mem.read64 (slotBase s i + 0x48#64 + 8)
  rw [BitVec.add_assoc]
  change (spilled s).read64 (slotBase s i + BitVec.ofNat 64 80) =
    s.mem.read64 (slotBase s i + BitVec.ofNat 64 80)
  exact read64_same _ (slot_footprint entry listed (off := 80) (width := 8) (by decide))

def slotGateTrace (s : State) (i : Nat) : List Access :=
  [⟨sitePC s.pc 30, some (slotBase s i + 0x68#64, 1), none⟩, event s.pc 31] ++
    if (slot s i).active then
      [event s.pc 32, event s.pc 33] ++
        if slotBase s i = s.readReg64 .x3 then []
        else [⟨sitePC s.pc 34, some (slotBase s i + 0x50#64, 8), none⟩,
          ⟨sitePC s.pc 35, some (candidateBase s + 8#64, 8), none⟩, event s.pc 36, event s.pc 37]
    else []

theorem slot_gate {initial s : State} (entry : Entry initial) (cursor : Cursor initial 30 s)
    {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if eligible initial i then 38 else 53) t ∧ LoopArgs initial t i counts ∧ trace.length ≤ 8 ∧ TraceGranted initial trace ∧ trace = slotGateTrace initial i := by
  let marker := slotBase initial i + 0x68#64
  have readGrant : s.mem.canRead marker 1 = true := by
    rw [cursor.mem]
    exact slot_read entry listed (off := 104) (width := 1) (by decide)
  have readSafe : ReadGrant initial marker 1 := grant_slot (off := 104) (width := 1) entry listed (by decide)
  have firstSafe := (TraceGranted.one (caller_read_granted entry 30 readSafe)).append (TraceGranted.plain entry 31)
  obtain ⟨load, c31⟩ := cursor.loadByteAt (j := 31) entry 9 22 0x68#64 marker rfl (by decide)
    (by rw [args.pointer]) readGrant rfl rfl
  let u := writeAt s 9 ((s.mem.read8 marker).zeroExtend 64) (sitePC initial.pc 31)
  have argsU : LoopArgs initial u i counts := args.scratch 9 _ _ (by decide)
  have width : (u.readReg .W32 (.gpr 9) == 0#64) = !(slot initial i).active := by
    change ((((u.readReg64 (.gpr 9)).truncate 32).zeroExtend 64) == 0#64) = _
    unfold u
    rw [write_same _ _ _ _ (by decide), cursor.mem]
    have actual := slot_tag entry listed (off := 104) (by decide)
    change (spilled initial).read8 marker = initial.mem.read8 marker at actual
    rw [actual]
    have byteTest (b : BitVec 8) :
        ((((b.zeroExtend 64).truncate 32).zeroExtend 64) == 0#64) = !(b != 0) := by
      by_cases zero : b = 0
      · subst b
        rfl
      · have check : ((b.zeroExtend 64).truncate 32).zeroExtend 64 ≠ 0 := by
          intro eq
          apply zero
          apply BitVec.toNat_inj.mp
          have value := congrArg BitVec.toNat eq
          have small := b.isLt
          change b.toNat < 256 at small
          simpa only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (show b.toNat < 2^64 by omega),
            Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega)] using value
        have eq64 : ((((b.zeroExtend 64).truncate 32).zeroExtend 64) == 0#64) = false :=
          Bool.eq_false_iff.mpr (fun equal => check (beq_iff_eq.mp equal))
        have ne8 : (b != 0#8) = true := bne_iff_ne.mpr zero
        exact eq64.trans (congrArg Bool.not ne8.symm)
    exact byteTest _
  cases active : (slot initial i).active with
  | false =>
    have test : (u.readReg .W32 (.gpr 9) == 0#64) = true := by rw [width, active]; rfl
    obtain ⟨skip, done⟩ := c31.cbzAt (j := 53) entry .W32 9 88 true rfl test rfl
    have notEligible : eligible initial i = false := by simp [eligible, active]
    rw [notEligible]
    exact ⟨_, _, load.append skip, done, argsU.keep (fun _ _ _ => rfl), by change 2 ≤ 8; decide, firstSafe, by simp [slotGateTrace, active, marker, event]⟩
  | true =>
    have test : (u.readReg .W32 (.gpr 9) == 0#64) = false := by rw [width, active]; rfl
    obtain ⟨alive, c32⟩ := c31.cbzAt (j := 32) entry .W32 9 88 false rfl test rfl
    let v := u.setPC (sitePC initial.pc 32)
    obtain ⟨exclude, c33⟩ := c32.compareAt (j := 33) entry (.gpr 22) (.gpr 21) rfl rfl
    let q := (v.setPState (compareFlags (v.readReg64 (.gpr 22)) (v.readReg64 (.gpr 21)))).setPC (sitePC initial.pc 33)
    have excluded : ConditionHolds .EQ q.pstate = decide (slotBase initial i = initial.readReg64 .x3) := by
      change (compareFlags (u.readReg64 (.gpr 22)) (u.readReg64 (.gpr 21))).z = _
      rw [compare_zero, argsU.pointer, argsU.args.excluded]
    have first := load.append (alive.append exclude)
    by_cases member : slotBase initial i = initial.readReg64 .x3
    · have test : ConditionHolds .EQ q.pstate = true := by rw [excluded, decide_eq_true member]
      obtain ⟨skip, done⟩ := c33.condAt (j := 53) entry .EQ 80 true rfl test rfl
      have notEligible : eligible initial i = false := by simp [eligible, slot, member]
      rw [notEligible]
      exact ⟨_, _, first.append skip, done, argsU.keep (fun _ _ _ => rfl), by change 4 ≤ 8; decide, firstSafe.append ((TraceGranted.plain entry 32).append (TraceGranted.plain entry 33)), by simp [slotGateTrace, active, member, marker, event]⟩
    · have test : ConditionHolds .EQ q.pstate = false := by rw [excluded, decide_eq_false member]
      obtain ⟨proceed, c34⟩ := c33.condAt (j := 34) entry .EQ 80 false rfl test rfl
      let w := q.setPC (sitePC initial.pc 34)
      let p := slotBase initial i + 0x50#64
      have allowed : w.mem.canRead p 8 = true := by
        change s.mem.canRead p 8 = true
        rw [cursor.mem]
        exact slot_read entry listed (off := 80) (width := 8) (by decide)
      have slotAddr : w.readReg64 (.gpr 22) + 0x50#64 = p := by
        change u.readReg64 (.gpr 22) + 0x50#64 = p
        rw [argsU.pointer]
      obtain ⟨slotRead, c35⟩ := c34.loadWordAt (j := 35) entry 9 22 0x50#64 p rfl
        (by decide) slotAddr allowed rfl rfl
      let y := writeAt w 9 (w.mem.read64 p) (sitePC initial.pc 35)
      let addr := candidateBase initial + 8#64
      have readCandidate : y.mem.canRead addr 8 = true := by
        change s.mem.canRead addr 8 = true
        rw [cursor.mem]
        simpa only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          (candidate_word entry 0 (by decide)).1
      have candAddr : y.readReg64 (.gpr 19) + 8#64 = addr := by
        change u.readReg64 (.gpr 19) + 8#64 = addr
        rw [argsU.args.candidate]
      obtain ⟨candRead, c36⟩ := c35.loadWordAt (j := 36) entry 10 19 8#64 addr rfl
        (by decide) candAddr readCandidate rfl rfl
      let z := writeAt y 10 (y.mem.read64 addr) (sitePC initial.pc 36)
      obtain ⟨compare, c37⟩ := c36.compareAt (j := 37) entry (.gpr 9) (.gpr 10) rfl rfl
      let endCompare := (z.setPState (compareFlags (z.readReg64 (.gpr 9)) (z.readReg64 (.gpr 10)))).setPC
        (sitePC initial.pc 37)
      have slotFam : z.readReg64 (.gpr 9) = (slot initial i).endpoint.family := by
        change s.mem.read64 p = _
        rw [cursor.mem]
        exact slot_family entry listed
      have candFam : z.readReg64 (.gpr 10) = (candidate initial).family := by
        change s.mem.read64 addr = _
        rw [cursor.mem]
        exact congrArg Endpoint.family (candidate_spill entry)
      have select : ConditionHolds .NE endCompare.pstate = !(eligible initial i) := by
        change (!(compareFlags (z.readReg64 (.gpr 9)) (z.readReg64 (.gpr 10))).z) = _
        rw [compare_zero, slotFam, candFam]
        have different : ((slot initial i).pointer != initial.readReg64 .x3) = true := bne_iff_ne.mpr member
        simp only [eligible, active, different, Bool.true_and]
        congr 1
      have target : BitVec.ofNat 64 (4 * (37 : Site).val) + (if !(eligible initial i) then 64#64 else 4#64) =
          BitVec.ofNat 64 (4 * (if eligible initial i then (38 : Site) else 53).val) := by
        cases eligible initial i <;> rfl
      have sSafe : ReadGrant initial p 8 := grant_slot (off := 80) (width := 8) entry listed (by decide)
      have cSafe : ReadGrant initial addr 8 := by
        simpa only [addr, candidateLoan, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          grant_candidate (off := 0) (width := 8) entry (by decide)
      have safe := firstSafe.append ((TraceGranted.plain entry 32).append ((TraceGranted.plain entry 33).append
        ((TraceGranted.one (caller_read_granted entry 34 sSafe)).append
          ((TraceGranted.one (caller_read_granted entry 35 cSafe)).append
            ((TraceGranted.plain entry 36).append (TraceGranted.plain entry 37))))))
      obtain ⟨jump, final⟩ := c37.condAt entry .NE 64 (!(eligible initial i)) rfl select target
      exact ⟨_, _, first.append (proceed.append (slotRead.append (candRead.append (compare.append jump)))),
        final, argsU.keep (fun r lo hi => by
          have n9 : r ≠ 9#5 := by intro eq; subst r; contradiction
          have n10 : r ≠ 10#5 := by intro eq; subst r; contradiction
          change z.readReg64 (.gpr r) = _
          exact (write_other _ _ _ _ _ n10).trans (write_other _ _ _ _ _ n9)), by change 8 ≤ 8; decide, safe, by simp [slotGateTrace, active, member, marker, p, addr, event]⟩

end Discv5.IPFits.ARM64
