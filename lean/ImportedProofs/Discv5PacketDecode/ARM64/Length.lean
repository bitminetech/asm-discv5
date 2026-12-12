import ImportedProofs.Discv5PacketDecode.ARM64.Native

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def compareLength (s : State) (count limit : Addr) : State :=
  (s.setPState (compareFlags count limit)).advancePC

def lengthExit (s : State) (count : Addr) : State :=
  let checkedMin := compareLength s count 63#64
  if count.toNat < 63 then checkedMin.setPC (s.pc + 560#64) else
  let checkedMax := compareLength checkedMin.advancePC count 1280#64
  if 1280 < count.toNat then checkedMax.setPC (s.pc + 560#64)
  else checkedMax.advancePC

theorem lengthExit_pc (s : State) (count : Addr) :
    (lengthExit s count).pc = s.pc + (if count.toNat < 63 ∨ 1280 < count.toNat then 560 else 16) := by
  unfold lengthExit compareLength
  by_cases short : count.toNat < 63
  · simp [short, State.setPC]
  · simp only [short, if_false, false_or]
    split <;> simp [State.advancePC, State.setPC, State.setPState, BitVec.add_assoc]

theorem lengthExit_frame (s : State) (count : Addr) :
    let t := lengthExit s count
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.regs = s.regs := by
  unfold lengthExit compareLength
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem higher (s : State) (delta left right : Addr)
    (flags : s.pstate = compareFlags left right) :
    execute (.bCond .HI delta) s =
      if right.toNat < left.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  change (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + delta) else s.advancePC) = _
  rw [flags, compare_carry, compare_zero]
  by_cases high : right.toNat < left.toNat
  · have different : left ≠ right := fun eq => by rw [eq] at high; omega
    simp [high, Nat.le_of_lt high, different]
  · by_cases same : left = right
    · simp [same]
    · have ne : left.toNat ≠ right.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
      have below : ¬ right.toNat ≤ left.toNat := by omega
      simp [high, below]

private def minimum : Instr := .addSubImm .W64 .SUBS .xzr .x23 63 false
private def maximum : Instr := .addSubImm .W64 .SUBS .xzr .x23 1280 false

private theorem min_decode (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 52 = some minimum := rfl

private theorem short_decode (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 56 = some (.bCond .CC 556#64) := rfl

private theorem max_decode (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 60 = some maximum := rfl

private theorem long_decode (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 64 = some (.bCond .HI 548#64) := rfl

def lengthEvents (pc sp : Addr) (count : Nat) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩ ::
  (if count < 63 then [⟨pc + 4#64, pc + 560#64, sp, sp, []⟩] else
    [⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
     ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
     ⟨pc + 12#64, if 1280 < count then pc + 560#64 else pc + 16#64, sp, sp, []⟩])

theorem length_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 52#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (lengthExit s (s.readReg64 .x23)) ∧
      (events.length = if (s.readReg64 .x23).toNat < 63 then 2 else 4) ∧
      events = lengthEvents s.pc s.sp (s.readReg64 .x23).toNat := by
  let count := s.readReg64 .x23
  change ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (lengthExit s count) ∧
    (events.length = if count.toNat < 63 then 2 else 4) ∧ events = lengthEvents s.pc s.sp count.toNat
  let checkedMin := compareLength s count 63#64
  have minStep : execute minimum s = checkedMin := rfl
  have afterMin : checkedMin.pc = base + 56#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have one := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (by decide) (min_decode calls) loaded (.localStep (by decide +kernel)) live
    (show (execute minimum s).status = .Running from live)
  rw [minStep] at one
  have low : execute (.bCond .CC 556#64) checkedMin =
      if count.toNat < 63 then checkedMin.setPC (s.pc + 560#64) else checkedMin.advancePC := by
    have step := Discv5.Action.ARM64.branch_low 0#64 checkedMin 556#64 count 63#64 rfl
    change execute (.bCond .CC 556#64) checkedMin =
      (if count.toNat < (63#64).toNat then checkedMin.setPC (checkedMin.pc + 556#64) else _) at step
    rw [step]
    change (if count.toNat < 63 then checkedMin.setPC (s.pc + 4#64 + 556#64) else _) = _
    rw [BitVec.add_assoc]
    rfl
  have liveLow : (execute (.bCond .CC 556#64) checkedMin).status = .Running := by
    rw [low]
    split <;> exact live
  have two := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
    afterMin (by decide) (short_decode calls) (one.keeps_code loaded)
    (.localStep (by decide +kernel)) (show checkedMin.status = .Running from live) liveLow
  rw [low] at two
  by_cases short : count.toNat < 63
  · rw [if_pos short] at two
    refine ⟨_, by simpa only [lengthExit, if_pos short] using one.append two, by simp [short], ?_⟩
    change [instructionObservation minimum s, instructionObservation (.bCond .CC 556#64) checkedMin] = _
    unfold lengthEvents
    rw [if_pos short]
    have next : execute (.bCond .CC 556#64) checkedMin = checkedMin.setPC (s.pc + 560#64) := by
      rw [low, if_pos short]
    change [instructionObservation minimum s,
      ⟨checkedMin.pc, (execute (.bCond .CC 556#64) checkedMin).pc, checkedMin.sp,
        (execute (.bCond .CC 556#64) checkedMin).sp, []⟩] = _
    rw [next]
    rfl
  · rw [if_neg short] at two
    let next := checkedMin.advancePC
    let checkedMax := compareLength next count 1280#64
    have maxStep : execute maximum next = checkedMax := rfl
    have nextPC : next.pc = base + 60#64 := by
      change checkedMin.pc + 4#64 = _
      rw [afterMin, BitVec.add_assoc]
      rfl
    have afterMax : checkedMax.pc = base + 64#64 := by
      change next.pc + 4#64 = _
      rw [nextPC, BitVec.add_assoc]
      rfl
    have three := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
      nextPC (by decide) (max_decode calls) ((one.append two).keeps_code loaded)
      (.localStep (by decide +kernel)) (show next.status = .Running from live)
      (show (execute maximum next).status = .Running from live)
    rw [maxStep] at three
    have high : execute (.bCond .HI 548#64) checkedMax =
        if 1280 < count.toNat then checkedMax.setPC (s.pc + 560#64) else checkedMax.advancePC := by
      rw [higher _ _ count 1280#64 rfl]
      change (if 1280 < count.toNat then checkedMax.setPC (s.pc + 4#64 + 4#64 + 4#64 + 548#64) else _) = _
      simp only [BitVec.add_assoc]
      rfl
    have liveHigh : (execute (.bCond .HI 548#64) checkedMax).status = .Running := by
      rw [high]
      split <;> exact live
    have four := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
      afterMax (by decide) (long_decode calls) ((one.append (two.append three)).keeps_code loaded)
      (.localStep (by decide +kernel)) (show checkedMax.status = .Running from live) liveHigh
    rw [high] at four
    refine ⟨_, by simpa only [lengthExit, if_neg short] using one.append (two.append (three.append four)),
      by simp [short], ?_⟩
    change [instructionObservation minimum s, instructionObservation (.bCond .CC 556#64) checkedMin,
      instructionObservation maximum next, instructionObservation (.bCond .HI 548#64) checkedMax] = _
    have second := low
    rw [if_neg short] at second
    unfold lengthEvents
    rw [if_neg short]
    change ([
      ⟨s.pc, checkedMin.pc, s.sp, checkedMin.sp, []⟩,
      ⟨checkedMin.pc, (execute (.bCond .CC 556#64) checkedMin).pc, checkedMin.sp,
        (execute (.bCond .CC 556#64) checkedMin).sp, []⟩,
      ⟨next.pc, checkedMax.pc, next.sp, checkedMax.sp, []⟩,
      ⟨checkedMax.pc, (execute (.bCond .HI 548#64) checkedMax).pc, checkedMax.sp,
        (execute (.bCond .HI 548#64) checkedMax).sp, []⟩] : List InstructionObservation) = _
    rw [second, high]
    split <;> simp [next, checkedMax, checkedMin, compareLength, State.advancePC, State.setPState,
      State.setPC, BitVec.add_assoc]

end Discv5.PacketDecode.ARM64
