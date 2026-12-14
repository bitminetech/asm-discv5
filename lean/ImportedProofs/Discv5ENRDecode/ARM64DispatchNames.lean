import ImportedProofs.Discv5ENRDecode.ARM64DispatchPorts

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.EntrySet.ARM64 (flags32 flags32_zero)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def nameWord (s : State) (offset : BitVec 64) : BitVec 32 :=
  s.mem.read32 (s.readReg64 .x16 + offset)

private theorem loadNameWord {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {off : BitVec 64}
    (bound : 4 * site < 2 ^ 64)
    (word : instruction base target site = some (.ldr .W32 .W32 false .x8 (.Offset .x16 off)))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (grant : s.mem.canRead (s.readReg64 .x16 + off) 4 = true) :
    Step (program base target) s (s.writeReg64 .x8 ((nameWord s off).zeroExtend 64)).advancePC := by
  simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
    Reg.x16, Reg.x8, nameWord, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, grant] using
    stepLoaded bound word pc loaded live

def compareKeyWord (base : BitVec 64) (off equal miss : BitVec 64) (s : State) : State :=
  let key := s.readReg32 .x9
  let name := nameWord s off
  let a := s.writeReg64 .x8 (name.zeroExtend 64)
  (a.setPState (flags32 key name)).setPC (base + if key = name then equal else miss)

/-- Compare the already loaded key word to the constant at the selected
image address. For three-byte keys the high byte is zero in both words. -/
private theorem compareKeyWord_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {off jump miss : BitVec 64}
    (bound : 4 * (site + 3) < 2 ^ 64)
    (wa : instruction base target site = some (.ldr .W32 .W32 false .x8 (.Offset .x16 off)))
    (wb : instruction base target (site + 1) = some (.addSubShift .W32 .SUBS .xzr .x9 .x8 .LSL 0))
    (wc : instruction base target (site + 2) = some (.bCond .NE jump))
    (landing : BitVec.ofNat 64 (4 * (site + 2)) + jump = miss)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x16 + off) 4 = true) :
    Steps (program base target) s (compareKeyWord base off (BitVec.ofNat 64 (4 * (site + 3))) miss s) := by
  let key := s.readReg32 .x9
  let name := nameWord s off
  let a := (s.writeReg64 .x8 (name.zeroExtend 64)).advancePC
  let b := (a.setPState (flags32 key name)).advancePC
  have addFour (n : Nat) : BitVec.ofNat 64 (4 * n) + 4#64 = BitVec.ofNat 64 (4 * (n + 1)) := by
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, BitVec.ofNat_add]
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc, addFour]
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (site + 2)) := by
    change a.pc + 4#64 = _
    rw [apc, BitVec.add_assoc, addFour]
  have sa : Step (program base target) s a := loadNameWord (by omega) wa pc live loaded read
  have sb : Step (program base target) a b := by
    have a9 : a.readReg32 .x9 = key := by
      change (a.readReg64 .x9).truncate 32 = _
      simp (config := {decide := true}) [a, key, State.readReg32, Reg.x8, Reg.x9]
    have a8 : a.readReg32 .x8 = name := by
      change (a.readReg64 .x8).truncate 32 = _
      simp [a, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg,
      State.writeReg, State.setPState, State.writeReg64, flags32, a9, a8, b] using
      stepLoaded (by omega) wb apc loaded live
  have z : b.pstate.z = decide (key = name) := flags32_zero _ _
  have sc : Step (program base target) b (compareKeyWord base off
      (BitVec.ofNat 64 (4 * (site + 3))) miss s) := by
    have shape : compareKeyWord base off (BitVec.ofNat 64 (4 * (site + 3))) miss s =
      b.setPC (base + if key = name then BitVec.ofNat 64 (4 * (site + 3)) else miss) := rfl
    rw [shape]
    have step := stepLoaded (by omega) wc bpc loaded live
    by_cases matchName : key = name
    · have next : b.pc + 4#64 = base + BitVec.ofNat 64 (4 * (site + 3)) := by
        rw [bpc, BitVec.add_assoc, addFour]
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, bpc,
        BitVec.add_assoc, landing] using step
  exact .step sa (.step sb (.step sc (.refl _)))

theorem udp4Name_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x2a8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x16 + 8#64) 4 = true) :
    Steps (program base target) s (compareKeyWord base 8 0x2b4 0x2ec s) := by
  apply compareKeyWord_steps (site := 170) (jump := 0x3c)
    (by decide) ?_ ?_ ?_ (by decide) pc live loaded read <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

theorem ipv6Name_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x2ec) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x16 + 12#64) 4 = true) :
    Steps (program base target) s (compareKeyWord base 12 0x2f8 0x3b0 s) := by
  apply compareKeyWord_steps (site := 187) (jump := 0xbc)
    (by decide) ?_ ?_ ?_ (by decide) pc live loaded read <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

theorem udp6Name_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x324) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x16 + 16#64) 4 = true) :
    Steps (program base target) s (compareKeyWord base 16 0x330 0x3b0 s) := by
  apply compareKeyWord_steps (site := 201) (jump := 0x84)
    (by decide) ?_ ?_ ?_ (by decide) pc live loaded read <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

def wireKey3 (s : State) : BitVec 32 :=
  (s.mem.read16 (s.readReg64 .x14)).zeroExtend 32 |||
    ((s.mem.read8 (s.readReg64 .x14 + 2#64)).zeroExtend 32 <<< 16)

def loadWireKey3 (base : BitVec 64) (s : State) : State :=
  let a := s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64)
  let b := a.writeReg64 .x8 ((s.mem.read8 (s.readReg64 .x14 + 2#64)).zeroExtend 64)
  (b.writeReg64 .x9 ((wireKey3 s).zeroExtend 64)).setPC (base + 0x2a8)

/-- Combine exactly three key bytes using the two-byte and one-byte native
loads, without reading the byte after the key. -/
theorem loadWireKey3_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x29c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readHalf : s.mem.canRead (s.readReg64 .x14) 2 = true)
    (readByte : s.mem.canRead (s.readReg64 .x14 + 2#64) 1 = true) :
    Steps (program base target) s (loadWireKey3 base s) := by
  let lo := s.mem.read16 (s.readReg64 .x14)
  let hi := s.mem.read8 (s.readReg64 .x14 + 2#64)
  let a := (s.writeReg64 .x9 (lo.zeroExtend 64)).advancePC
  let b := (a.writeReg64 .x8 (hi.zeroExtend 64)).advancePC
  let c := (b.writeReg64 .x9 ((wireKey3 s).zeroExtend 64)).advancePC
  have wa : instruction base target 167 = some (.ldr .W32 .H16 false .x9 (.Offset .x14 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 168 = some (.ldr .W32 .B8 false .x8 (.Offset .x14 2)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 169 = some (.logicalShift .W32 .ORR .x9 .x9 .x8 .LSL 16) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x2a0 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x2a4 := by simp [b, apc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    change s.mem.canRead (s.readReg64 (.gpr 14#5)) 2 = true at readHalf
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x14, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, readHalf, a, lo] using
      stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have reg14 : a.readReg64 .x14 = s.readReg64 .x14 := by simp [a, Reg.x9, Reg.x14]
    have grant : a.mem.canRead (s.readReg64 .x14 + 2#64) 1 = true := readByte
    have data : a.mem.read8 (s.readReg64 .x14 + 2#64) = hi := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      reg14, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, grant, data, b] using
      stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have b9 : b.readReg32 .x9 = lo.zeroExtend 32 := by
      change (b.readReg64 .x9).truncate 32 = _
      simp [b, a, Reg.x8, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    have b8 : b.readReg32 .x8 = hi.zeroExtend 32 := by
      change (b.readReg64 .x8).truncate 32 = _
      simp [b, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
      State.readReg, State.writeReg, b9, b8, c, Reg.x9, wireKey3, lo, hi, BitVec.zeroExtend] using
      stepLoaded (by decide) wc bpc loaded live
  have next : b.pc + 4#64 = base + 0x2a8 := by rw [bpc, BitVec.add_assoc]; rfl
  have eq : c = loadWireKey3 base s := by
    change (b.writeReg64 .x9 ((wireKey3 s).zeroExtend 64)).setPC (b.pc + 4#64) = _
    rw [next]
    rfl
  exact eq ▸ .step sa (.step sb (.step sc (.refl _)))

def loadWireKey4 (base : BitVec 64) (s : State) : State :=
  (s.writeReg64 .x9 ((s.mem.read32 (s.readReg64 .x14)).zeroExtend 64)).setPC (base + 0x324)

theorem loadWireKey4_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x320) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x14) 4 = true) :
    Steps (program base target) s (loadWireKey4 base s) := by
  have w : instruction base target 200 = some (.ldr .W32 .W32 false .x9 (.Offset .x14 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  let t := (s.writeReg64 .x9 ((s.mem.read32 (s.readReg64 .x14)).zeroExtend 64)).advancePC
  have st : Step (program base target) s t := by
    change s.mem.canRead (s.readReg64 (.gpr 14#5)) 4 = true at read
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x14, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, t, read] using
      stepLoaded (by decide) w pc loaded live
  have next : s.pc + 4#64 = base + 0x324 := by rw [pc, BitVec.add_assoc]; rfl
  have eq : t = loadWireKey4 base s := by
    change (s.writeReg64 .x9 ((s.mem.read32 (s.readReg64 .x14)).zeroExtend 64)).setPC (s.pc + 4#64) = _
    rw [next]
    rfl
  exact eq ▸ .step st (.refl _)

structure NameDispatchFrame (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  regs : ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

private theorem NameDispatchFrame.trans {a b c : State}
    (ab : NameDispatchFrame a b) (bc : NameDispatchFrame b c) : NameDispatchFrame a c :=
  ⟨bc.memory.trans ab.memory, bc.stack.trans ab.stack, bc.status.trans ab.status,
    fun r n8 n9 => (bc.regs r n8 n9).trans (ab.regs r n8 n9)⟩

private theorem compareKeyWord_frame (base off equal miss : BitVec 64) (s : State) :
    NameDispatchFrame s (compareKeyWord base off equal miss s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r n8 _
  simp [compareKeyWord, State.setPC, State.setPState, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, n8]

private theorem compareKeyWord_preservesKey (base off equal miss : BitVec 64) (s : State) :
    (compareKeyWord base off equal miss s).readReg32 .x9 = s.readReg32 .x9 := by
  change ((compareKeyWord base off equal miss s).readReg64 .x9).truncate 32 = _
  have keep : (compareKeyWord base off equal miss s).readReg64 .x9 = s.readReg64 .x9 := by
    simp (config := {decide := true}) [compareKeyWord, Reg.x8, Reg.x9]
  exact congrArg (BitVec.truncate 32) keep

/-- Connect the three-byte native comparisons to the true linked names.
A non-matching key reaches the next pair without touching its value. -/
theorem dispatchName3 {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x29c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (read : s.mem.canRead (s.readReg64 .x14) 3 = true) :
    ∃ t, Steps (program base target) s t ∧ NameDispatchFrame s t ∧
      t.pc = (base + if wireKey3 s = 0x00706475 then 0x2b4 else
        if wireKey3 s = 0x00367069 then 0x2f8 else 0x3b0) := by
  let a := loadWireKey3 base s
  let b := compareKeyWord base 8 0x2b4 0x2ec a
  let c := compareKeyWord base 12 0x2f8 0x3b0 b
  have splitRead := (Bool.and_eq_true_iff.mp
    ((Discv5.Copy.ARM64.canRead_split s.mem (s.readReg64 .x14) 2 1) ▸ read))
  have sa : Steps (program base target) s a := loadWireKey3_steps pc live loaded splitRead.1 splitRead.2
  have af : NameDispatchFrame s a := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro r n8 n9
    simp [a, loadWireKey3, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, n8, n9]
  have akey : a.readReg32 .x9 = wireKey3 s := by
    change (a.readReg64 .x9).truncate 32 = _
    simp [a, loadWireKey3, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  have a16 := (af.regs 16#5 (by decide) (by decide)).trans x16
  have aread : a.mem.canRead (a.readReg64 .x16 + 8#64) 4 = true := by
    rw [a16, af.memory]
    exact table.canRead 8 4 (by decide)
  have sb : Steps (program base target) a b := udp4Name_steps rfl live loaded aread
  have bframe : NameDispatchFrame a b := compareKeyWord_frame ..
  have bf := af.trans bframe
  have udp : nameWord a 8 = 0x00706475 := by
    unfold nameWord
    rw [a16, af.memory]
    exact table.names.2.2.2.1
  have bpc : b.pc = (base + if wireKey3 s = 0x00706475 then 0x2b4 else 0x2ec) := by
    change base + (if a.readReg32 .x9 = nameWord a 8 then 0x2b4 else 0x2ec) = _
    rw [akey, udp]
  by_cases isUDP : wireKey3 s = 0x00706475
  · refine ⟨b, appendSteps sa sb, bf, ?_⟩
    simpa only [if_pos isUDP] using bpc
  · rw [if_neg isUDP] at bpc
    have b16 := (bf.regs 16#5 (by decide) (by decide)).trans x16
    have bread : b.mem.canRead (b.readReg64 .x16 + 12#64) 4 = true := by
      rw [b16, bf.memory]
      exact table.canRead 12 4 (by decide)
    have sc : Steps (program base target) b c := ipv6Name_steps bpc live loaded bread
    have ip : nameWord b 12 = 0x00367069 := by
      unfold nameWord
      rw [b16, bf.memory]
      exact table.names.2.2.2.2.1
    have bkey : b.readReg32 .x9 = wireKey3 s := (compareKeyWord_preservesKey ..).trans akey
    refine ⟨c, appendSteps (appendSteps sa sb) sc, bf.trans (compareKeyWord_frame ..), ?_⟩
    change base + (if b.readReg32 .x9 = nameWord b 12 then 0x2f8 else 0x3b0) = _
    rw [bkey, ip, if_neg isUDP]

/-- The four-byte dispatch recognizes only the linked udp6 name. -/
theorem dispatchName4 {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x320) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (read : s.mem.canRead (s.readReg64 .x14) 4 = true) :
    ∃ t, Steps (program base target) s t ∧ NameDispatchFrame s t ∧
      t.pc = (base + if s.mem.read32 (s.readReg64 .x14) = 0x36706475 then 0x330 else 0x3b0) := by
  let a := loadWireKey4 base s
  let b := compareKeyWord base 16 0x330 0x3b0 a
  have sa : Steps (program base target) s a := loadWireKey4_steps pc live loaded read
  have af : NameDispatchFrame s a := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro r _ n9
    simp [a, loadWireKey4, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n9]
  have a16 := (af.regs 16#5 (by decide) (by decide)).trans x16
  have aread : a.mem.canRead (a.readReg64 .x16 + 16#64) 4 = true := by
    rw [a16, af.memory]
    exact table.canRead 16 4 (by decide)
  have sb : Steps (program base target) a b := udp6Name_steps rfl live loaded aread
  have akey : a.readReg32 .x9 = s.mem.read32 (s.readReg64 .x14) := by
    change (a.readReg64 .x9).truncate 32 = _
    simp [a, loadWireKey4, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  have udp : nameWord a 16 = 0x36706475 := by
    unfold nameWord
    rw [a16, af.memory]
    exact table.names.2.2.2.2.2.1
  refine ⟨b, appendSteps sa sb, af.trans (compareKeyWord_frame ..), ?_⟩
  change base + (if a.readReg32 .x9 = nameWord a 16 then 0x330 else 0x3b0) = _
  rw [akey, udp]

end Discv5.ENRDecode.ARM64
