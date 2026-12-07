import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ENREndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)

set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxHeartbeats 1300000

private theorem kept_go (s : State) : kept s.advancePC = kept s := rfl
private theorem kept_mem (s : State) (m : Memory) : kept (s.setMem m) = kept s := rfl

def loadRecord64 (initial s : State) (reg : BitVec 5) (off : Nat) : State :=
  (s.writeReg64 (.gpr reg) (initial.mem.read64 (source initial + BitVec.ofNat 64 off))).advancePC

private theorem read64_at {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (reg : BitVec 5) (off : Nat)
    (low : 80 ≤ off) (fit : off + 8 ≤ 128) (scratch : Volatile reg)
    (atPC : s.pc = sitePC initial.pc i) (src : source s = source initial)
    (instr : instructionAt i = .ldr .W64 .X64 false (.gpr reg) (.Offset .x0 (BitVec.ofNat 64 off)))
    (expected : observationAt initial i =
      ⟨sitePC initial.pc i, instructionAt i, some (source initial + BitVec.ofNat 64 off, 8), none⟩) :
    Segment initial s (loadRecord64 initial s reg off) [i] := by
  have loan := inputSlice entry active.frame off 8 low fit
  have same := read64_same _ loan.2
  have effect : (program initial.pc).evalInst (instructionAt i) s = loadRecord64 initial s reg off := by
    rw [instr]
    have executed := load64 initial.pc s reg 0 (BitVec.ofNat 64 off)
      (by change s.mem.canRead (source s + BitVec.ofNat 64 off) 8 = true; rw [src]; exact loan.1)
    change (program initial.pc).evalInst _ s =
      (s.writeReg64 (.gpr reg) (s.mem.read64 (source s + BitVec.ofNat 64 off))).advancePC at executed
    rw [src, same] at executed
    exact executed
  have event : observe s (instructionAt i) = observationAt initial i := by
    rw [expected, instr]
    change (⟨s.pc, _, some (source s + BitVec.ofNat 64 off, 8), none⟩ : Observation) = _
    rw [atPC, src]
  exact onSite entry active i atPC effect event (Frame.refl _ _)
    (kept_writeReg s reg _ scratch)

def storeOutput64 (initial s : State) (reg : BitVec 5) (off : Nat) : State :=
  (s.setMem (s.mem.write64 (destination initial + BitVec.ofNat 64 off) (s.readReg64 (.gpr reg)))).advancePC

private theorem put64_at {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (reg : BitVec 5) (off : Nat) (fit : off + 8 ≤ 32)
    (atPC : s.pc = sitePC initial.pc i)
    (instr : instructionAt i = .str .X64 (.gpr reg) (.Offset (.gpr 1) (BitVec.ofNat 64 off)))
    (expected : observationAt initial i =
      ⟨sitePC initial.pc i, instructionAt i, none, some (destination initial + BitVec.ofNat 64 off, 8)⟩) :
    Segment initial s (storeOutput64 initial s reg off) [i] := by
  have target := kept_destination active.keep
  have loan := outputSlice entry active.frame off 8 fit
  have effect : (program initial.pc).evalInst (instructionAt i) s = storeOutput64 initial s reg off := by
    rw [instr]
    have executed := store64 initial.pc s reg 1 (BitVec.ofNat 64 off)
      (by change s.mem.canWrite (destination s + BitVec.ofNat 64 off) 8 = true; rw [target]; exact loan)
    change (program initial.pc).evalInst _ s =
      (s.setMem (s.mem.write64 (destination s + BitVec.ofNat 64 off) (s.readReg64 (.gpr reg)))).advancePC at executed
    rw [target] at executed
    exact executed
  have event : observe s (instructionAt i) = observationAt initial i := by
    rw [expected, instr]
    change (⟨s.pc, _, none, some (destination s + BitVec.ofNat 64 off, 8)⟩ : Observation) = _
    rw [atPC, target]
  exact onSite entry active i atPC effect event (Frame.write64 _ _ _ fit) rfl

def storeOutputPair (initial s : State) (a b : Reg) (off : Nat) : State :=
  (s.setMem ((s.mem.write64 (destination initial + BitVec.ofNat 64 off) (s.readReg64 a)).write64
    (destination initial + BitVec.ofNat 64 (off + 8)) (s.readReg64 b))).advancePC

private theorem putPair_at {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (a b : Reg) (off : Nat) (fit : off + 16 ≤ 32)
    (atPC : s.pc = sitePC initial.pc i)
    (instr : instructionAt i = .stp .W64 a b (.Offset (.gpr 1) (BitVec.ofNat 64 off)))
    (expected : observationAt initial i =
      ⟨sitePC initial.pc i, instructionAt i, none, some (destination initial + BitVec.ofNat 64 off, 16)⟩) :
    Segment initial s (storeOutputPair initial s a b off) [i] := by
  have target := kept_destination active.keep
  have left := outputSlice entry active.frame off 8 (by omega)
  have right := outputSlice entry active.frame (off + 8) 8 (by omega)
  have loc : destination initial + BitVec.ofNat 64 off + 8#64 =
      destination initial + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have effect : (program initial.pc).evalInst (instructionAt i) s = storeOutputPair initial s a b off := by
    rw [instr]
    have executed := store_pair initial.pc s a b 1 (BitVec.ofNat 64 off)
      (by change s.mem.canWrite (destination s + BitVec.ofNat 64 off) 8 = true; rw [target]; exact left)
      (by change s.mem.canWrite (destination s + BitVec.ofNat 64 off + 8#64) 8 = true; rw [target, loc]; exact right)
    change (program initial.pc).evalInst _ s =
      (s.setMem ((s.mem.write64 (destination s + BitVec.ofNat 64 off) (s.readReg64 a)).write64
        (destination s + BitVec.ofNat 64 off + 8#64) (s.readReg64 b))).advancePC at executed
    rw [target, loc] at executed
    exact executed
  have event : observe s (instructionAt i) = observationAt initial i := by
    rw [expected, instr]
    change (⟨s.pc, _, none, some (destination s + BitVec.ofNat 64 off, 16)⟩ : Observation) = _
    rw [atPC, target]
  have frame := (Frame.write64 (base := destination initial) s.mem off (s.readReg64 a) (by omega)).trans
    (Frame.write64 (base := destination initial) _ (off + 8) (s.readReg64 b) (by omega))
  exact onSite entry active i atPC effect event frame rfl

private theorem immediate_at {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (dst : BitVec 5) (v : BitVec 16) (scratch : Volatile dst)
    (atPC : s.pc = sitePC initial.pc i)
    (instr : instructionAt i = .moveWide .W64 .MOVZ (.gpr dst) v 0)
    (expected : observationAt initial i = ⟨sitePC initial.pc i, instructionAt i, none, none⟩) :
    Segment initial s ((s.writeReg64 (.gpr dst) (v.zeroExtend 64)).advancePC) [i] := by
  have effect : (program initial.pc).evalInst (instructionAt i) s =
      (s.writeReg64 (.gpr dst) (v.zeroExtend 64)).advancePC := by
    rw [instr]
    simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]
  have event : observe s (instructionAt i) = observationAt initial i := by
    rw [expected, instr]
    change (⟨s.pc, _, none, none⟩ : Observation) = _
    rw [atPC]
  exact onSite entry active i atPC effect event (Frame.refl _ _) (kept_writeReg s dst _ scratch)

private theorem retire_at {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (atPC : s.pc = sitePC initial.pc i)
    (instr : instructionAt i = .ret .lr)
    (expected : observationAt initial i = ⟨sitePC initial.pc i, instructionAt i, none, none⟩) :
    Segment initial s (s.setPC (link initial)) [i] := by
  have effect : (program initial.pc).evalInst (instructionAt i) s = s.setPC (link initial) := by
    rw [instr]
    change s.setPC (link s) = _
    rw [kept_link active.keep]
  have event : observe s (instructionAt i) = observationAt initial i := by
    rw [expected, instr]
    change (⟨s.pc, _, none, none⟩ : Observation) = _
    rw [atPC]
  exact onSite entry active i atPC effect event (Frame.refl _ _) rfl

def clear (m : Memory) (out : Addr) : Memory :=
  (((m.write64 out 0).write64 (out + 8#64) 0).write64 (out + 16#64) 0).write64 (out + 24#64) 0

theorem setup {s : State} (entry : Entry s) :
    let cleared := storeOutputPair s (storeOutputPair s s .xzr .xzr 0) .xzr .xzr 16
    let loaded := loadRecord64 s cleared 9 120
    Segment s s loaded [0,1,2] ∧ loaded.mem = clear s.mem (destination s) ∧
      loaded.pc = sitePC s.pc 3 ∧ source loaded = source s ∧
      loaded.readReg64 (.gpr 9) = (fields s.mem (source s)).presence := by
  let mid := storeOutputPair s s .xzr .xzr 0
  let cleared := storeOutputPair s mid .xzr .xzr 16
  let loaded := loadRecord64 s cleared 9 120
  have start : s.pc = sitePC s.pc 0 := by change s.pc = s.pc + 0#64; rw [BitVec.add_zero]
  have event0 : observationAt s 0 =
    ⟨sitePC s.pc 0, instructionAt 0, none, some (destination s + BitVec.ofNat 64 0, 16)⟩ := by
    change _ = (⟨sitePC s.pc 0, instructionAt 0, none, some (destination s + 0#64, 16)⟩ : Observation)
    rw [BitVec.add_zero]
    rfl
  have zero := putPair_at entry (Active.refl s) 0 .xzr .xzr 0 (by decide) start rfl event0
  have pc1 : mid.pc = sitePC s.pc 1 := nextPC 0 1 start rfl
  have one := putPair_at entry ((Active.refl s).advance zero) 1 .xzr .xzr 16 (by decide) pc1 rfl rfl
  have prelude := zero.trans one
  have pc2 : cleared.pc = sitePC s.pc 2 := nextPC 1 2 pc1 rfl
  have two := read64_at entry ((Active.refl s).advance prelude) 2 9 120 (by decide) (by decide)
    (by simp [Volatile]) pc2 rfl rfl rfl
  refine ⟨prelude.trans two, ?_, nextPC 2 3 pc2 rfl, rfl, rfl⟩
  change (((s.mem.write64 (destination s + 0#64) 0).write64 (destination s + 8#64) 0).write64
    (destination s + 16#64) 0).write64 (destination s + 24#64) 0 = _
  rw [BitVec.add_zero]
  rfl

private theorem forwardPC (base : Addr) (i j : Site) (off : Addr)
    (eq : 4 * i.val + off.toNat = 4 * j.val) :
    sitePC base i + off = sitePC base j := by
  unfold sitePC
  rw [show off = BitVec.ofNat 64 off.toNat by simp, BitVec.add_assoc, ← BitVec.ofNat_add, eq]

private theorem checkMask {initial s : State} (entry : Entry initial) (active : Active initial s)
    (maskSlot cmpSlot jumpSlot accepted rejected : Site) (mask : BitVec 12) (delta : Addr)
    (atPC : s.pc = sitePC initial.pc maskSlot)
    (next : maskSlot.val + 1 = cmpSlot.val) (steps : cmpSlot.val + 1 = jumpSlot.val)
    (fall : jumpSlot.val + 1 = accepted.val) (jump : 4 * jumpSlot.val + delta.toNat = 4 * rejected.val)
    (maskInstr : instructionAt maskSlot = .logicalImm .W64 .AND (.gpr 10) (.gpr 9) (mask.zeroExtend 64))
    (cmpInstr : instructionAt cmpSlot = .addSubImm .W64 .SUBS .xzr (.gpr 10) mask false)
    (jumpInstr : instructionAt jumpSlot = .bCond .NE delta)
    (maskEvent : observationAt initial maskSlot = ⟨sitePC initial.pc maskSlot, instructionAt maskSlot, none, none⟩)
    (cmpEvent : observationAt initial cmpSlot = ⟨sitePC initial.pc cmpSlot, instructionAt cmpSlot, none, none⟩)
    (jumpEvent : observationAt initial jumpSlot = ⟨sitePC initial.pc jumpSlot, instructionAt jumpSlot, none, none⟩)
    (flags : s.readReg64 (.gpr 9) = (fields initial.mem (source initial)).presence) :
    let ok := ((fields initial.mem (source initial)).presence &&& mask.zeroExtend 64) == mask.zeroExtend 64
    ∃ t, Segment initial s t [maskSlot, cmpSlot,jumpSlot] ∧
      t.pc = sitePC initial.pc (if ok then accepted else rejected) ∧
      t.mem = s.mem ∧ source t = source s ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := by
  let masked := s.readReg64 (.gpr 9) &&& mask.zeroExtend 64
  let m := (s.writeReg64 (.gpr 10) masked).advancePC
  have execution : (program initial.pc).evalInst (instructionAt maskSlot) s = m := by
    rw [maskInstr]
    rfl
  have observed : observe s (instructionAt maskSlot) = observationAt initial maskSlot := by
    rw [maskEvent, maskInstr]
    change (⟨s.pc, _, none, none⟩ : Observation) = _
    rw [atPC]
  have first := onSite entry active maskSlot atPC execution observed (Frame.refl _ _) (kept_x10 _ _)
  have mp : m.pc = sitePC initial.pc cmpSlot := nextPC maskSlot cmpSlot atPC next
  let status := (AddWithCarry64 masked (~~~mask.zeroExtend 64) true).2
  let n := (m.setPState status).advancePC
  have tested : (program initial.pc).evalInst (instructionAt cmpSlot) m = n := by
    rw [cmpInstr, compare_imm]
    rfl
  have seen : observe m (instructionAt cmpSlot) = observationAt initial cmpSlot := by
    rw [cmpEvent, cmpInstr]
    change (⟨m.pc, _, none, none⟩ : Observation) = _
    rw [mp]
  have second := onSite entry (active.advance first) cmpSlot mp tested seen (Frame.refl _ _) rfl
  have np : n.pc = sitePC initial.pc jumpSlot := nextPC cmpSlot jumpSlot mp steps
  let ok := ((fields initial.mem (source initial)).presence &&& mask.zeroExtend 64) == mask.zeroExtend 64
  let t := n.setPC (sitePC initial.pc (if ok then accepted else rejected))
  have condition : n.pstate.z = ok := by
    change status.z = _
    rw [show status.z = (masked == mask.zeroExtend 64) from Discv5.IPLAN.ARM64.cmp64_eq _ _]
    unfold masked ok
    rw [flags]
  have jumped : (program initial.pc).evalInst (instructionAt jumpSlot) n = t := by
    rw [jumpInstr]
    change (if !n.pstate.z then n.setPC (n.pc + delta) else n.advancePC) = _
    rw [condition, np]
    have taken := forwardPC initial.pc jumpSlot rejected delta jump
    have fallen := nextPC jumpSlot accepted np fall
    cases selected : ok
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, t, selected]
      rw [taken]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, t, selected]
      change n.setPC (n.pc + 4#64) = _
      rw [fallen]
  have branchEvent : observe n (instructionAt jumpSlot) = observationAt initial jumpSlot := by
    rw [jumpEvent, jumpInstr]
    change (⟨n.pc, _, none, none⟩ : Observation) = _
    rw [np]
  have path := first.trans second
  have branch := onSite entry (active.advance path) jumpSlot np jumped branchEvent (Frame.refl _ _) rfl
  exact ⟨t, path.trans branch, rfl, rfl, rfl, rfl⟩

private theorem checkPort {initial s : State} (entry : Entry initial) (active : Active initial s)
    (readSlot jumpSlot accepted rejected : Site) (offset : Nat) (delta : Addr)
    (atPC : s.pc = sitePC initial.pc readSlot) (sourceSame : source s = source initial)
    (low : 80 ≤ offset) (fit : offset + 8 ≤ 128)
    (next : readSlot.val + 1 = jumpSlot.val) (fall : jumpSlot.val + 1 = accepted.val)
    (jump : 4 * jumpSlot.val + delta.toNat = 4 * rejected.val)
    (readInstr : instructionAt readSlot = .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 (BitVec.ofNat 64 offset)))
    (jumpInstr : instructionAt jumpSlot = .cbz .W64 false (.gpr 10) delta)
    (readEvent : observationAt initial readSlot =
      ⟨sitePC initial.pc readSlot, instructionAt readSlot,
        some (source initial + BitVec.ofNat 64 offset, 8), none⟩)
    (jumpEvent : observationAt initial jumpSlot = ⟨sitePC initial.pc jumpSlot, instructionAt jumpSlot, none, none⟩) :
    let port := initial.mem.read64 (source initial + BitVec.ofNat 64 offset)
    ∃ t, Segment initial s t [readSlot, jumpSlot] ∧
      t.pc = sitePC initial.pc (if port = 0#64 then rejected else accepted) ∧
      t.mem = s.mem ∧ source t = source s ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      t.readReg64 (.gpr 10) = port := by
  let port := initial.mem.read64 (source initial + BitVec.ofNat 64 offset)
  let m := loadRecord64 initial s 10 offset
  have read := read64_at entry active readSlot 10 offset low fit (by simp [Volatile])
    atPC sourceSame readInstr readEvent
  have mp : m.pc = sitePC initial.pc jumpSlot := nextPC readSlot jumpSlot atPC next
  let t := m.setPC (sitePC initial.pc (if port = 0#64 then rejected else accepted))
  have effect : (program initial.pc).evalInst (instructionAt jumpSlot) m = t := by
    rw [jumpInstr]
    change (if port == 0#64 then m.setPC (m.pc + delta) else m.advancePC) = _
    by_cases zero : port = 0#64
    · simp only [zero, BEq.rfl, if_true, t]
      rw [mp, forwardPC initial.pc jumpSlot rejected delta jump]
    · simp only [show (port == 0#64) = false by simp [zero], Bool.false_eq_true, if_false, t, if_neg zero]
      change m.setPC (m.pc + 4#64) = _
      rw [nextPC jumpSlot accepted mp fall]
  have event : observe m (instructionAt jumpSlot) = observationAt initial jumpSlot := by
    rw [jumpEvent, jumpInstr]
    change (⟨m.pc, _, none, none⟩ : Observation) = _
    rw [mp]
  have branch := onSite entry (active.advance read) jumpSlot mp effect event (Frame.refl _ _) rfl
  exact ⟨t, read.trans branch, rfl, rfl, rfl, rfl, rfl⟩

private theorem finish {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i j : Site) (value : BitVec 16) (atPC : s.pc = sitePC initial.pc i) (step : i.val + 1 = j.val)
    (imm : instructionAt i = .moveWide .W64 .MOVZ .x0 value 0) (ret : instructionAt j = .ret .lr)
    (immEvent : observationAt initial i = ⟨sitePC initial.pc i, instructionAt i, none, none⟩)
    (retEvent : observationAt initial j = ⟨sitePC initial.pc j, instructionAt j, none, none⟩) :
    ∃ t, Segment initial s t [i,j] ∧ t.pc = link initial ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = value.zeroExtend 64 := by
  let m := (s.writeReg64 .x0 (value.zeroExtend 64)).advancePC
  have first := immediate_at entry active i 0 value (by simp [Volatile]) atPC imm immEvent
  have last := retire_at entry (active.advance first) j (nextPC i j atPC step) ret retEvent
  refine ⟨m.setPC (link initial), first.trans last, rfl, rfl, ?_⟩
  change (s.writeReg64 .x0 (value.zeroExtend 64)).readReg64 .x0 = _
  simp [State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

private theorem load_ipv4 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 11) (same : source s = source initial) :
    Segment initial s
      ((s.writeReg64 (.gpr 10) ((fields initial.mem (source initial)).ip4.zeroExtend 64)).advancePC) [11] := by
  have loan := inputSlice entry active.frame 80 4 (by decide) (by decide)
  have stable := read32_same _ loan.2
  have effect := load32 initial.pc s 10 0 80#64
    (by change s.mem.canRead (source s + 80#64) 4 = true; rw [same]; exact loan.1)
  have localRead : (program initial.pc).evalInst (instructionAt 11) s =
      (s.writeReg64 (.gpr 10) ((fields initial.mem (source initial)).ip4.zeroExtend 64)).advancePC := by
    change (program initial.pc).evalInst _ s =
      (s.writeReg64 (.gpr 10) ((s.mem.read32 (source s + 80#64)).zeroExtend 64)).advancePC at effect
    rw [same, stable] at effect
    exact effect
  have observed : observe s (instructionAt 11) = observationAt initial 11 := by
    change (⟨s.pc, _, some (source s + 80#64, 4), none⟩ : Observation) = _
    rw [same, pc]
    rfl
  exact onSite entry active 11 pc localRead observed (Frame.refl _ _) (kept_x10 _ _)

private theorem put_ipv4 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 12) :
    Segment initial s ((s.setMem (s.mem.write32 (destination initial + 16#64)
      (s.readReg32 (.gpr 10)))).advancePC) [12] := by
  have target := kept_destination active.keep
  have loan := outputSlice entry active.frame 16 4 (by decide)
  have effect := store32 initial.pc s 10 1 16#64
    (by change s.mem.canWrite (destination s + 16#64) 4 = true; rw [target]; exact loan)
  have write : (program initial.pc).evalInst (instructionAt 12) s =
      (s.setMem (s.mem.write32 (destination initial + 16#64) (s.readReg32 (.gpr 10)))).advancePC := by
    change (program initial.pc).evalInst _ s =
      (s.setMem (s.mem.write32 (destination s + 16#64) (s.readReg32 (.gpr 10)))).advancePC at effect
    rw [target] at effect
    exact effect
  have observed : observe s (instructionAt 12) = observationAt initial 12 := by
    change (⟨s.pc, _, none, some (destination s + 16#64, 4)⟩ : Observation) = _
    rw [target, pc]
    rfl
  exact onSite entry active 12 pc write observed (Frame.write32 _ 16 _ (by decide)) rfl

private theorem load_ipv6 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 25) (src : source s = source initial) :
    Segment initial s (((s.writeReg64 (.gpr 10) (fields initial.mem (source initial)).ip6Low).writeReg64
      (.gpr 11) (fields initial.mem (source initial)).ip6High).advancePC) [25] := by
  have loan0 := inputSlice entry active.frame 96 8 (by decide) (by decide)
  have loan1 := inputSlice entry active.frame 104 8 (by decide) (by decide)
  have same0 := read64_same _ loan0.2
  have same1 := read64_same _ loan1.2
  have addressEq : source initial + 96#64 + 8#64 = source initial + 104#64 := by
    rw [BitVec.add_assoc]; rfl
  have native := load_pair initial.pc s (.gpr 10) (.gpr 11) 0 96#64
    (by change s.mem.canRead (source s + 96#64) 8 = true; rw [src]; exact loan0.1)
    (by change s.mem.canRead (source s + 96#64 + 8#64) 8 = true; rw [src, addressEq]; exact loan1.1)
  have effect : (program initial.pc).evalInst (instructionAt 25) s =
      ((s.writeReg64 (.gpr 10) (fields initial.mem (source initial)).ip6Low).writeReg64 (.gpr 11)
        (fields initial.mem (source initial)).ip6High).advancePC := by
    change (program initial.pc).evalInst _ s =
      ((s.writeReg64 (.gpr 10) (s.mem.read64 (source s + 96#64))).writeReg64 (.gpr 11)
        (s.mem.read64 (source s + 96#64 + 8#64))).advancePC at native
    rw [src, addressEq, same0, same1] at native
    exact native
  have event : observe s (instructionAt 25) = observationAt initial 25 := by
    change (⟨s.pc, _, some (source s + 96#64, 16), none⟩ : Observation) = _
    rw [pc, src]
    rfl
  exact onSite entry active 25 pc effect event (Frame.refl _ _)
    ((kept_x11 _ _).trans (kept_x10 _ _))

def ipv4Write (m : Memory) (p : Addr) (r : RecordFields) : Memory :=
  ((m.write64 p r.port4).write64 (p + 8#64) 4).write32 (p + 16#64) r.ip4

def ipv6Write (m : Memory) (p : Addr) (r : RecordFields) : Memory :=
  (((m.write64 p (selectedPort6 r)).write64 (p + 8#64) 6).write64 (p + 16#64) r.ip6Low).write64 (p + 24#64) r.ip6High

private theorem emit_ipv4 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 8) (src : source s = source initial)
    (port : s.readReg64 (.gpr 10) = (fields initial.mem (source initial)).port4) :
    ∃ t, Segment initial s t [8,9,10,11,12,13,14] ∧ t.pc = link initial ∧
      t.mem = ipv4Write s.mem (destination initial) (fields initial.mem (source initial)) ∧
      t.readReg64 .x0 = 1#64 := by
  let m := storeOutput64 initial s 10 0
  let n := (m.writeReg64 (.gpr 10) 4#64).advancePC
  let u := storeOutput64 initial n 10 8
  let v := (u.writeReg64 (.gpr 10) ((fields initial.mem (source initial)).ip4.zeroExtend 64)).advancePC
  let w := (v.setMem (v.mem.write32 (destination initial + 16#64) (v.readReg32 (.gpr 10)))).advancePC
  have event : observationAt initial 8 =
      ⟨sitePC initial.pc 8, instructionAt 8, none, some (destination initial + BitVec.ofNat 64 0, 8)⟩ := by
    change _ = (⟨sitePC initial.pc 8, instructionAt 8, none, some (destination initial + 0#64, 8)⟩ : Observation)
    rw [BitVec.add_zero]
    rfl
  have first := put64_at entry active 8 10 0 (by decide) pc rfl event
  have mp : m.pc = sitePC initial.pc 9 := nextPC 8 9 pc rfl
  have second := immediate_at entry (active.advance first) 9 10 4 (by simp [Volatile]) mp rfl rfl
  have np : n.pc = sitePC initial.pc 10 := nextPC 9 10 mp rfl
  have prefix3 := first.trans second
  have third := put64_at entry (active.advance prefix3) 10 10 8 (by decide) np rfl rfl
  have up : u.pc = sitePC initial.pc 11 := nextPC 10 11 np rfl
  have prefix4 := prefix3.trans third
  have fourth := load_ipv4 entry (active.advance prefix4) up src
  have vp : v.pc = sitePC initial.pc 12 := nextPC 11 12 up rfl
  have prefix5 := prefix4.trans fourth
  have fifth := put_ipv4 entry (active.advance prefix5) vp
  have wp : w.pc = sitePC initial.pc 13 := nextPC 12 13 vp rfl
  have prefix6 := prefix5.trans fifth
  obtain ⟨t, tail, returned, memory, value⟩ := finish entry (active.advance prefix6) 13 14 1 wp rfl rfl rfl rfl rfl
  refine ⟨t, prefix6.trans tail, returned, memory.trans ?_, value⟩
  unfold ipv4Write
  change ((s.mem.write64 (destination initial + 0#64) (s.readReg64 (.gpr 10))).write64
    (destination initial + 8#64) 4).write32 (destination initial + 16#64)
      (((fields initial.mem (source initial)).ip4.zeroExtend 64).setWidth 32) = _
  rw [BitVec.add_zero, port]
  simp [BitVec.zeroExtend]

private theorem emit_ipv6 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 22) (src : source s = source initial)
    (port : s.readReg64 (.gpr 10) = selectedPort6 (fields initial.mem (source initial))) :
    ∃ t, Segment initial s t [22,23,24,25,26,27,28] ∧ t.pc = link initial ∧
      t.mem = ipv6Write s.mem (destination initial) (fields initial.mem (source initial)) ∧
      t.readReg64 .x0 = 1#64 := by
  let m := storeOutput64 initial s 10 0
  let n := (m.writeReg64 (.gpr 10) 6#64).advancePC
  let u := storeOutput64 initial n 10 8
  let v := ((u.writeReg64 (.gpr 10) (fields initial.mem (source initial)).ip6Low).writeReg64
    (.gpr 11) (fields initial.mem (source initial)).ip6High).advancePC
  let w := storeOutputPair initial v (.gpr 10) (.gpr 11) 16
  have event : observationAt initial 22 =
      ⟨sitePC initial.pc 22, instructionAt 22, none, some (destination initial + BitVec.ofNat 64 0, 8)⟩ := by
    change _ = (⟨sitePC initial.pc 22, instructionAt 22, none, some (destination initial + 0#64, 8)⟩ : Observation)
    rw [BitVec.add_zero]
    rfl
  have first := put64_at entry active 22 10 0 (by decide) pc rfl event
  have mp : m.pc = sitePC initial.pc 23 := nextPC 22 23 pc rfl
  have second := immediate_at entry (active.advance first) 23 10 6 (by simp [Volatile]) mp rfl rfl
  have np : n.pc = sitePC initial.pc 24 := nextPC 23 24 mp rfl
  have prefix3 := first.trans second
  have third := put64_at entry (active.advance prefix3) 24 10 8 (by decide) np rfl rfl
  have up : u.pc = sitePC initial.pc 25 := nextPC 24 25 np rfl
  have prefix4 := prefix3.trans third
  have fourth := load_ipv6 entry (active.advance prefix4) up src
  have vp : v.pc = sitePC initial.pc 26 := nextPC 25 26 up rfl
  have prefix5 := prefix4.trans fourth
  have fifth := putPair_at entry (active.advance prefix5) 26 (.gpr 10) (.gpr 11) 16 (by decide) vp rfl rfl
  have wp : w.pc = sitePC initial.pc 27 := nextPC 26 27 vp rfl
  have prefix6 := prefix5.trans fifth
  obtain ⟨t, tail, returned, memory, value⟩ := finish entry (active.advance prefix6) 27 28 1 wp rfl rfl rfl rfl rfl
  refine ⟨t, prefix6.trans tail, returned, memory.trans ?_, value⟩
  unfold ipv6Write
  change (((s.mem.write64 (destination initial + 0#64) (s.readReg64 (.gpr 10))).write64
    (destination initial + 8#64) 6).write64 (destination initial + 16#64)
      (fields initial.mem (source initial)).ip6Low).write64 (destination initial + 24#64)
        (fields initial.mem (source initial)).ip6High = _
  rw [BitVec.add_zero, port]

theorem accepts4_route (r : RecordFields) : accepts4 r = (route4 r && (r.port4 != 0#64)) := by
  unfold accepts4 route4
  rw [flags4]

theorem accepts6_route (r : RecordFields) : accepts6 r = (route6 r && (selectedPort6 r != 0#64)) := rfl

private theorem test6Bit {initial s : State} (entry : Entry initial) (active : Active initial s)
    (i yes no : Site) (bit : Nat) (nzero : Bool) (disp : Addr)
    (pc : s.pc = sitePC initial.pc i)
    (opcode : instructionAt i = .tbz .W32 nzero (.gpr 9) bit disp)
    (branch : 4 * i.val + disp.toNat = 4 * yes.val) (fall : i.val + 1 = no.val)
    (event : observationAt initial i = ⟨sitePC initial.pc i, instructionAt i, none, none⟩)
    (selected : Bool) (condition : ((s.readReg64 (.gpr 9)).getLsbD bit == nzero) = selected) :
    let t := s.setPC (sitePC initial.pc (if selected then yes else no))
    Segment initial s t [i] := by
  have effect : (program initial.pc).evalInst (instructionAt i) s =
      s.setPC (sitePC initial.pc (if selected then yes else no)) := by
    rw [opcode]
    change (if ((s.readReg64 (.gpr 9)).getLsbD bit == nzero) then s.setPC (s.pc + disp)
      else s.setPC (s.pc + 4#64)) = _
    have target := forwardPC initial.pc i yes disp branch
    have after := nextPC i no (s := s.setPC (sitePC initial.pc i)) rfl fall
    rw [condition, pc, target]
    change (if selected then s.setPC (sitePC initial.pc yes) else s.setPC (sitePC initial.pc i + 4#64)) = _
    rw [show sitePC initial.pc i + 4#64 = sitePC initial.pc no from after]
    cases selected <;> rfl
  have seen : observe s (instructionAt i) = observationAt initial i := by
    rw [event, opcode]
    change (⟨s.pc, _, none, none⟩ : Observation) = _
    rw [pc]
  exact onSite entry active i pc effect seen (Frame.refl _ _) rfl

private theorem selected_port {initial s : State} (entry : Entry initial) (active : Active initial s)
    (pc : s.pc = sitePC initial.pc 21) (src : source s = source initial)
    (port : s.readReg64 (.gpr 10) = selectedPort6 (fields initial.mem (source initial))) :
    let r := fields initial.mem (source initial)
    ∃ t, Segment initial s t (portTail (selectedPort6 r)) ∧ t.pc = link initial ∧
      t.mem = (if selectedPort6 r = 0#64 then s.mem else ipv6Write s.mem (destination initial) r) ∧
      t.readReg64 .x0 = (if selectedPort6 r = 0#64 then 0#64 else 1#64) := by
  let r := fields initial.mem (source initial)
  by_cases zero : selectedPort6 (fields initial.mem (source initial)) = 0#64
  · have effect : (program initial.pc).evalInst (instructionAt 21) s = s.setPC (sitePC initial.pc 29) := by
      change (if s.readReg64 (.gpr 10) == 0#64 then s.setPC (s.pc + 32#64) else s.advancePC) = _
      rw [port, show selectedPort6 (fields initial.mem (source initial)) = 0#64 from zero]
      change s.setPC (s.pc + 32#64) = _
      rw [pc, forwardPC initial.pc 21 29 (32#64) (by decide)]
    have seen : observe s (instructionAt 21) = observationAt initial 21 := by
      change (⟨s.pc, _, none, none⟩ : Observation) = _
      rw [pc]
      rfl
    have branch := onSite entry active 21 pc effect seen (Frame.refl _ _) rfl
    obtain ⟨t, tail, returned, mem, value⟩ :=
      finish entry (active.advance branch) 29 30 0 rfl rfl rfl rfl rfl rfl
    exact ⟨t, by simpa [portTail, reject6, r, zero] using branch.trans tail, returned,
      by simpa [zero] using mem, by simpa [zero] using value⟩
  · have effect : (program initial.pc).evalInst (instructionAt 21) s = s.setPC (sitePC initial.pc 22) := by
      change (if s.readReg64 (.gpr 10) == 0#64 then s.setPC (s.pc + 32#64) else s.advancePC) = _
      rw [port, show (selectedPort6 (fields initial.mem (source initial)) == 0#64) = false from beq_eq_false_iff_ne.mpr zero]
      change s.setPC (s.pc + 4#64) = _
      rw [nextPC 21 22 pc rfl]
    have seen : observe s (instructionAt 21) = observationAt initial 21 := by
      change (⟨s.pc, _, none, none⟩ : Observation) = _
      rw [pc]
      rfl
    have branch := onSite entry active 21 pc effect seen (Frame.refl _ _) rfl
    obtain ⟨t, tail, returned, mem, value⟩ := emit_ipv6 entry (active.advance branch) rfl src port
    exact ⟨t, by simpa [portTail, r, zero] using branch.trans tail, returned,
      by simpa [zero] using mem, by simpa [zero] using value⟩

private theorem run6 {initial s : State} (entry : Entry initial) (active : Active initial s)
    (atPC : s.pc = sitePC initial.pc 15) (src : source s = source initial)
    (flags : s.readReg64 (.gpr 9) = (fields initial.mem (source initial)).presence) :
    let r := fields initial.mem (source initial)
    ∃ t, Segment initial s t (tail6 r) ∧ t.pc = link initial ∧
      t.mem = (if accepts6 r then ipv6Write s.mem (destination initial) r else s.mem) ∧
      t.readReg64 .x0 = (if accepts6 r then 1#64 else 0#64) := by
  let r := fields initial.mem (source initial)
  cases addr : (fields initial.mem (source initial)).presence.getLsbD 2 with
  | false =>
    have addrElem : (fields initial.mem (source initial)).presence[2] = false := by simpa using addr
    have reject := test6Bit entry active 15 29 16 2 false 56 atPC rfl (by decide) rfl rfl true (by rw [flags, addr]; rfl)
    obtain ⟨t, tail, returned, mem, value⟩ :=
      finish entry (active.advance reject) 29 30 0 rfl rfl rfl rfl rfl rfl
    exact ⟨t, by simpa [tail6, route6, addr, addrElem, r, reject6] using reject.trans tail, returned,
      by simpa [accepts6, addr, addrElem, r] using mem, by simpa [accepts6, addr, addrElem, r] using value⟩
  | true =>
    have addrElem : (fields initial.mem (source initial)).presence[2] = true := by simpa using addr
    let a := s.setPC (sitePC initial.pc 16)
    have begin := test6Bit entry active 15 29 16 2 false 56 atPC rfl (by decide) rfl rfl false (by rw [flags, addr]; rfl)
    have aActive := active.advance begin
    cases specific : (fields initial.mem (source initial)).presence.getLsbD 3 with
    | true =>
      have specificElem : (fields initial.mem (source initial)).presence[3] = true := by simpa using specific
      have select := test6Bit entry aActive 16 20 17 3 true 16 rfl rfl (by decide) rfl rfl true
        (by change ((s.readReg64 (.gpr 9)).getLsbD 3 == true) = _; rw [flags, specific]; rfl)
      let b := a.setPC (sitePC initial.pc 20)
      have head := begin.trans select
      have read := read64_at entry (active.advance head) 20 10 112 (by decide) (by decide)
        (by simp [Volatile]) rfl src rfl rfl
      let c := loadRecord64 initial b 10 112
      have head := head.trans read
      have bitPort : c.readReg64 (.gpr 10) = selectedPort6 r := by
        change r.port6 = _
        simp [selectedPort6, specific, specificElem, r]
      obtain ⟨t, tail, returned, mem, value⟩ :=
        selected_port entry (active.advance head) (nextPC 20 21 (s := b) rfl rfl) src bitPort
      exact ⟨t, by simpa [tail6, route6, addr, addrElem, specific, specificElem, selectedPort6, r] using head.trans tail, returned,
        by simpa [accepts6, addr, addrElem, ne_eq, r] using mem,
        by simpa [accepts6, addr, addrElem, ne_eq, r] using value⟩
    | false =>
      have specificElem : (fields initial.mem (source initial)).presence[3] = false := by simpa using specific
      let b := a.setPC (sitePC initial.pc 17)
      have select := test6Bit entry aActive 16 20 17 3 true 16 rfl rfl (by decide) rfl rfl false
        (by change ((s.readReg64 (.gpr 9)).getLsbD 3 == true) = _; rw [flags, specific]; rfl)
      have head := begin.trans select
      cases inherit : (fields initial.mem (source initial)).presence.getLsbD 1 with
      | false =>
        have inheritElem : (fields initial.mem (source initial)).presence[1] = false := by simpa using inherit
        have skip := test6Bit entry (active.advance head) 17 29 18 1 false 48 rfl rfl (by decide) rfl rfl true
          (by change ((s.readReg64 (.gpr 9)).getLsbD 1 == false) = _; rw [flags, inherit]; rfl)
        have head := head.trans skip
        obtain ⟨t, tail, returned, mem, value⟩ :=
          finish entry (active.advance head) 29 30 0 rfl rfl rfl rfl rfl rfl
        exact ⟨t, by simpa [tail6, route6, addr, addrElem, specific, specificElem, inherit, inheritElem, reject6, r] using head.trans tail, returned,
          by simpa [accepts6, addr, addrElem, selectedPort6, specific, specificElem, inherit, inheritElem, r] using mem,
          by simpa [accepts6, addr, addrElem, selectedPort6, specific, specificElem, inherit, inheritElem, r] using value⟩
      | true =>
        have inheritElem : (fields initial.mem (source initial)).presence[1] = true := by simpa using inherit
        let c := b.setPC (sitePC initial.pc 18)
        have useInherited := test6Bit entry (active.advance head) 17 29 18 1 false 48 rfl rfl (by decide) rfl rfl false
          (by change ((s.readReg64 (.gpr 9)).getLsbD 1 == false) = _; rw [flags, inherit]; rfl)
        have head := head.trans useInherited
        have read := read64_at entry (active.advance head) 18 10 88 (by decide) (by decide)
          (by simp [Volatile]) rfl src rfl rfl
        let d := loadRecord64 initial c 10 88
        have head := head.trans read
        have effect : (program initial.pc).evalInst (instructionAt 19) d = d.setPC (sitePC initial.pc 21) := by
          change d.setPC (d.pc + 8#64) = _
          have pos : d.pc = sitePC initial.pc 19 := nextPC 18 19 (s := c) rfl rfl
          rw [pos, forwardPC initial.pc 19 21 (8#64) (by decide)]
        have pos : d.pc = sitePC initial.pc 19 := nextPC 18 19 (s := c) rfl rfl
        have seen : observe d (instructionAt 19) = observationAt initial 19 := by
          change (⟨d.pc, _, none, none⟩ : Observation) = _
          rw [pos]
          rfl
        have jump := onSite entry (active.advance head) 19 pos effect seen (Frame.refl _ _) rfl
        have head := head.trans jump
        have bitPort : (d.setPC (sitePC initial.pc 21)).readReg64 (.gpr 10) = selectedPort6 r := by
          change r.port4 = _
          simp [selectedPort6, specific, specificElem, inherit, inheritElem, r]
        obtain ⟨t, tail, returned, mem, value⟩ :=
          selected_port entry (active.advance head) rfl src bitPort
        exact ⟨t, by simpa [tail6, route6, addr, addrElem, specific, specificElem, inherit, inheritElem, selectedPort6, r] using head.trans tail, returned,
          by simpa [accepts6, addr, addrElem, ne_eq, r] using mem,
          by simpa [accepts6, addr, addrElem, ne_eq, r] using value⟩

def rendered (s : State) : Memory :=
  let r := fields s.mem (source s)
  let reset := clear s.mem (destination s)
  if accepts4 r then ipv4Write reset (destination s) r
  else if accepts6 r then ipv6Write reset (destination s) r
  else reset

private theorem reference_code (r : RecordFields) :
    (reference r).1 = (if accepts4 r || accepts6 r then 1#64 else 0#64) := by
  unfold reference
  cases a : accepts4 r <;> cases b : accepts6 r <;> simp [a, b]

theorem native_enr {s : State} (entry : Entry s) :
    let r := fields s.mem (source s)
    ∃ t, Segment s s t (route r) ∧ t.pc = link s ∧ t.mem = rendered s ∧
      t.readReg64 .x0 = (reference r).1 := by
  let r := fields s.mem (source s)
  let c := storeOutputPair s (storeOutputPair s s .xzr .xzr 0) .xzr .xzr 16
  let start := loadRecord64 s c 9 120
  have ready := setup entry
  obtain ⟨initialSegment, zeros, atStart, pointer, flags⟩ := ready
  have live := (Active.refl s).advance initialSegment
  obtain ⟨m, mask, atNext, memory, src, flag⟩ :=
    checkMask entry live 3 4 5 6 15 3 40 atStart rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl flags
  change m.pc = sitePC s.pc (if route4 r then 6 else 15) at atNext
  have first := initialSegment.trans mask
  by_cases included : route4 r = true
  · rw [if_pos included] at atNext
    obtain ⟨n, port, next, still, src', flag', value⟩ :=
      checkPort entry ((Active.refl s).advance first) 6 7 8 15 88 32 atNext (src.trans pointer)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
    change n.pc = sitePC s.pc (if r.port4 = 0#64 then 15 else 8) at next
    have before := first.trans port
    have fullReset := still.trans (memory.trans zeros)
    by_cases zero : r.port4 = 0#64
    · rw [if_pos zero] at next
      have rejected : accepts4 r = false := by simp [accepts4_route, included, zero]
      obtain ⟨t, tail, returned, written, result⟩ :=
        run6 entry ((Active.refl s).advance before) next (src'.trans (src.trans pointer)) (flag'.trans (flag.trans flags))
      exact ⟨t, by simpa [route, r, included, zero] using before.trans tail, returned,
        by simpa [rendered, r, rejected, fullReset] using written,
        by simpa [reference_code, r, rejected] using result⟩
    · rw [if_neg zero] at next
      have accepted : accepts4 r = true := by simp [accepts4_route, included, zero]
      obtain ⟨t, tail, returned, written, result⟩ :=
        emit_ipv4 entry ((Active.refl s).advance before) next (src'.trans (src.trans pointer)) value
      exact ⟨t, by simpa [route, r, included, zero] using before.trans tail, returned,
        by simpa [rendered, r, accepted, fullReset] using written,
        by simpa [reference_code, r, accepted] using result⟩
  · rw [if_neg included] at atNext
    have rejected : accepts4 r = false := by cases h : route4 r <;> simp_all [accepts4_route]
    obtain ⟨t, tail, returned, written, result⟩ :=
      run6 entry ((Active.refl s).advance first) atNext (src.trans pointer) (flag.trans flags)
    have fullReset := memory.trans zeros
    exact ⟨t, by simpa [route, r, included] using first.trans tail, returned,
      by simpa [rendered, r, rejected, fullReset] using written,
      by simpa [reference_code, r, rejected] using result⟩

end Discv5.ENREndpoint.ARM64
