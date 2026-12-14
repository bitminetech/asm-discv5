import ImportedProofs.Discv5ENRDecode.ARM64PairAddress
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)
open Discv5.ENREndpoint.ARM64 (word32Bytes write32_bytes slice_inside)
open Crypto.ARM64.Imported (codeLoaded_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem storePair32 {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {r : Reg} {offset : BitVec 64}
    (bound : 4 * site < 2 ^ 64)
    (instr : instruction base target site = some (.str .W32 r (.Offset .x17 offset)))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (write : s.mem.canWrite (s.readReg64 .x17 + offset) 4 = true) :
    Step (program base target) s
      (s.setMem (s.mem.write32 (s.readReg64 .x17 + offset) ((s.readReg64 r).truncate 32))).advancePC := by
  have step := stepLoaded bound instr pc loaded live
  simpa [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, write] using step

private theorem loadPair64 {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {r : Reg} {offset : BitVec 64}
    (bound : 4 * site < 2 ^ 64)
    (instr : instruction base target site = some (.ldr .W64 .X64 false r (.Offset .x12 offset)))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x12 + offset) 8 = true) :
    Step (program base target) s
      (s.writeReg64 r (s.mem.read64 (s.readReg64 .x12 + offset))).advancePC := by
  have step := stepLoaded bound instr pc loaded live
  simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
    read] using step

def PairFrame (out : BitVec 64) (initial final : Memory) : Prop :=
  (∀ a, ¬Within out 24 a → final.cells a = initial.cells a) ∧
    ∀ a, final.perm a = initial.perm a

theorem PairFrame.trans {out : BitVec 64} {a b c : Memory}
    (first : PairFrame out a b) (second : PairFrame out b c) : PairFrame out a c :=
  ⟨fun q outside => (second.1 q outside).trans (first.1 q outside),
    fun q => (second.2 q).trans (first.2 q)⟩

theorem PairFrame.write32 {out : BitVec 64} (m : Memory) (off : Nat) (v : BitVec 32)
    (fit : off + 4 ≤ 24) : PairFrame out m (m.write32 (out + BitVec.ofNat 64 off) v) := by
  rw [write32_bytes]
  refine ⟨?_, fun a => writeBytes_perm m _ a (word32Bytes v)⟩
  intro x outside
  exact writeBytes_outside m _ x (word32Bytes v) fun near => outside (slice_inside fit near)

theorem PairFrame.canWrite {out a : BitVec 64} {m n : Memory}
    (frame : PairFrame out m n) (width : Nat) : n.canWrite a width = m.canWrite a width := by
  unfold Memory.canWrite
  induction width generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, frame.2, ih]

theorem loadedAfterPairFrame {p : Program} {m n : Memory} {out : BitVec 64}
    (loaded : p.CodeLoaded m)
    (frame : PairFrame out m n)
    (apart : ∀ i < p.code.length, ¬Within out 24 (p.base + BitVec.ofNat 64 i)) :
    p.CodeLoaded n := by
  obtain ⟨aligned, valid, bytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, valid, ?_⟩
  intro i bound
  have same := frame.1 _ (apart i bound)
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using bytes i bound

def pairWritePrefix (base : BitVec 64) (s : State) : State :=
  let out := s.readReg64 .x17
  let row := s.readReg64 .x12
  let key := s.readReg64 .x14 - s.readReg64 .x22
  let len := s.readReg64 .x15
  let kind := s.mem.read64 row
  let mem := ((s.mem.write32 out (key.truncate 32)).write32 (out + 4) (len.truncate 32))
    |>.write32 (out + 16) (kind.truncate 32)
  (((s.writeReg64 .x9 key).writeReg64 .x9 kind).setMem mem).setPC (base + 0x1dc)

/-- Publish the key's wire offset and width and the value's actual kind.
The exact memory effect is limited to three four-byte stores. -/
theorem pairWritePrefix_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1c8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (apart : ∀ i < (program base target).code.length,
      ¬Within (s.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i))
    (rowApart : ∀ i < 8, ¬Within (s.readReg64 .x17) 24 (s.readReg64 .x12 + BitVec.ofNat 64 i))
    (rowRead : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (writeKey : s.mem.canWrite (s.readReg64 .x17) 4 = true)
    (writeLen : s.mem.canWrite (s.readReg64 .x17 + 4#64) 4 = true)
    (writeKind : s.mem.canWrite (s.readReg64 .x17 + 16#64) 4 = true) :
    Steps (program base target) s (pairWritePrefix base s) := by
  let out := s.readReg64 .x17
  let row := s.readReg64 .x12
  let key := s.readReg64 .x14 - s.readReg64 .x22
  let len := s.readReg64 .x15
  let kind := s.mem.read64 row
  let m₁ := s.mem.write32 out (key.truncate 32)
  let m₂ := m₁.write32 (out + 4#64) (len.truncate 32)
  let m₃ := m₂.write32 (out + 16#64) (kind.truncate 32)
  let a := (s.writeReg64 .x9 key).advancePC
  let b := (a.setMem m₁).advancePC
  let c := (b.setMem m₂).advancePC
  let d := (c.writeReg64 .x9 kind).advancePC
  let t := (d.setMem m₃).advancePC
  have wa : instruction base target 114 = some (.addSubShift .W64 .SUB .x9 .x14 .x22 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 115 = some (.str .W32 .x9 (.Offset .x17 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 116 = some (.str .W32 .x15 (.Offset .x17 4)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 117 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 118 = some (.str .W32 .x9 (.Offset .x17 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1cc := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x1d0 := by simp [b, apc, State.setMem, BitVec.add_assoc]
  have cpc : c.pc = base + 0x1d4 := by simp [c, bpc, State.setMem, BitVec.add_assoc]
  have dpc : d.pc = base + 0x1d8 := by simp [d, cpc, BitVec.add_assoc]
  have f₁ : PairFrame out s.mem m₁ := by
    simpa [m₁] using PairFrame.write32 (out := out) s.mem 0 (key.truncate 32) (by decide)
  have f₂ : PairFrame out s.mem m₂ :=
    f₁.trans (PairFrame.write32 m₁ 4 (len.truncate 32) (by decide))
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, key, a, Crypto.ARM64.Imported.addWithCarry64_sub] using step
  have ax17 : a.readReg64 .x17 = out := by
    simp (config := {decide := true}) [a, out, Reg.x9, Reg.x17]
  have sb : Step (program base target) a b := by
    have grant : a.mem.canWrite (a.readReg64 .x17 + 0#64) 4 = true := by
      rw [ax17, BitVec.add_zero]
      exact writeKey
    have step := storePair32 (by decide) wb apc live loaded grant
    have ax9 : a.readReg64 .x9 = key := by simp [a, Reg.x9]
    simpa [b, m₁, ax17, ax9] using step
  have bx17 : b.readReg64 .x17 = out := ax17
  have sc : Step (program base target) b c := by
    have bw : b.mem.canWrite (out + 4#64) 4 = true :=
      (f₁.canWrite 4).trans writeLen
    have grant : b.mem.canWrite (b.readReg64 .x17 + 4#64) 4 = true := bx17.symm ▸ bw
    have step := storePair32 (by decide) wc bpc live (loadedAfterPairFrame loaded f₁ apart) grant
    have bx15 : b.readReg64 .x15 = len := by
      change a.readReg64 .x15 = _
      simp (config := {decide := true}) [a, len, Reg.x9, Reg.x15]
    simpa [c, m₂, bx17, bx15] using step
  have sd : Step (program base target) c d := by
    have cx12 : c.readReg64 .x12 = row := by
      change a.readReg64 .x12 = _
      simp (config := {decide := true}) [a, row, Reg.x9, Reg.x12]
    have same : ∀ i < 8, c.mem.cells (row + BitVec.ofNat 64 i) = s.mem.cells (row + BitVec.ofNat 64 i) :=
      fun i bound => f₂.1 _ (rowApart i bound)
    have read : c.mem.canRead row 8 = true := (Discv5.ENREndpoint.ARM64.canRead_same row 8 same).trans rowRead
    have value : c.mem.read64 row = kind := Discv5.ENREndpoint.ARM64.read64_same row same
    have grant : c.mem.canRead (c.readReg64 .x12 + 0#64) 8 = true := by
      rw [cx12, BitVec.add_zero]
      exact read
    have step := loadPair64 (by decide) wd cpc live (loadedAfterPairFrame loaded f₂ apart) grant
    simpa [d, cx12, value] using step
  have st : Step (program base target) d t := by
    have dx17 : d.readReg64 .x17 = out := by
      change (a.writeReg64 .x9 kind).readReg64 .x17 = out
      simp (config := {decide := true}) [Reg.x9, Reg.x17, ax17]
    have dw : d.mem.canWrite (out + 16#64) 4 = true :=
      (f₂.canWrite 4).trans writeKind
    have grant : d.mem.canWrite (d.readReg64 .x17 + 16#64) 4 = true := dx17.symm ▸ dw
    have step := storePair32 (by decide) wt dpc live (loadedAfterPairFrame loaded f₂ apart) grant
    have dx9 : d.readReg64 .x9 = kind := by simp [d, Reg.x9]
    simpa [t, m₃, dx17, dx9] using step
  have eq : t = pairWritePrefix base s := by
    simp only [t, d, c, b, a, pairWritePrefix, State.advancePC, State.setPC, State.setMem, State.writeReg64,
      m₁, m₂, m₃, out, row, len, key, kind, pc, BitVec.add_assoc]
    rfl
  exact eq ▸ (show Steps (program base target) s t from
    .step sa (.step sb (.step sc (.step sd (.step st (.refl t))))))

def pairValueFields (base : BitVec 64) (s : State) : State :=
  let row := s.readReg64 .x12
  let kind := s.readReg64 .x9
  let a := (s.writeReg64 .x10 (s.mem.read64 (row + 8))).writeReg64 .x11 (s.mem.read64 (row + 16))
  (a.setPState (AddWithCarry64 kind (~~~1#64) true).2).setPC
    (base + if kind = 1 then 0x220 else 0x1ec)

/-- Load the value's payload offset and width. String values go directly to
the payload-offset stores. List values first reconstruct the header span. -/
theorem pairValueFields_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1dc) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (offset : s.mem.canRead (s.readReg64 .x12 + 8#64) 8 = true)
    (width : s.mem.canRead (s.readReg64 .x12 + 16#64) 8 = true) :
    Steps (program base target) s (pairValueFields base s) := by
  let row := s.readReg64 .x12
  let kind := s.readReg64 .x9
  let a := (s.writeReg64 .x10 (s.mem.read64 (row + 8#64))).advancePC
  let b := (a.writeReg64 .x11 (s.mem.read64 (row + 16#64))).advancePC
  let c := (b.setPState (AddWithCarry64 kind (~~~1#64) true).2).advancePC
  have wa : instruction base target 119 = some (.ldr .W64 .X64 false .x10 (.Offset .x12 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 120 = some (.ldr .W64 .X64 false .x11 (.Offset .x12 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 121 = some (.addSubImm .W64 .SUBS .xzr .x9 1 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 122 = some (.bCond .EQ 0x38) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x1e0 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x1e4 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x1e8 := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := loadPair64 (by decide) wa pc live loaded offset
  have a12 : a.readReg64 .x12 = row := by simp (config := {decide := true}) [a, row, Reg.x10, Reg.x12]
  have sb : Step (program base target) a b := by
    have readable : a.mem.canRead (a.readReg64 .x12 + 16#64) 8 = true := by
      rw [a12]
      exact width
    simpa [b, a12] using loadPair64 (by decide) wb apc live loaded readable
  have b9 : b.readReg64 .x9 = kind := by
    simp (config := {decide := true}) [b, a, kind, Reg.x9, Reg.x10, Reg.x11]
  have sc : Step (program base target) b c := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, b9, c] using stepLoaded (by decide) wc bpc loaded live
  have zero : c.pstate.z = (kind == 1#64) := subZero kind 1#64
  have shape : pairValueFields base s =
      c.setPC (base + if kind = 1 then 0x220 else 0x1ec) := rfl
  have st : Step (program base target) c (pairValueFields base s) := by
    rw [shape]
    have branch := stepLoaded (by decide) wt cpc loaded live
    by_cases bytes : kind = 1#64
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, bytes, cpc,
        BitVec.add_assoc] using branch
    · have next : c.pc + 4#64 = base + 0x1ec := by rw [cpc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, bytes, next,
        State.advancePC] using branch
  exact .step sa (.step sb (.step sc (.step st (.refl _))))

def pairSpanMemory (s : State) : Memory :=
  let out := s.readReg64 .x17
  (s.mem.write32 (out + 8) ((s.readReg64 .x10).truncate 32)).write32
    (out + 12) ((s.readReg64 .x11).truncate 32)

private theorem pairSpanStores {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat}
    (fits : 4 * (site + 2) < 2 ^ 64)
    (wa : instruction base target site = some (.str .W32 .x10 (.Offset .x17 8)))
    (wb : instruction base target (site + 1) = some (.str .W32 .x11 (.Offset .x17 12)))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (apart : ∀ i < (program base target).code.length,
      ¬Within (s.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i))
    (writeOffset : s.mem.canWrite (s.readReg64 .x17 + 8#64) 4 = true)
    (writeWidth : s.mem.canWrite (s.readReg64 .x17 + 12#64) 4 = true) :
    Steps (program base target) s
      ((s.setMem (pairSpanMemory s)).setPC (base + BitVec.ofNat 64 (4 * (site + 2)))) ∧
    PairFrame (s.readReg64 .x17) s.mem (pairSpanMemory s) := by
  let out := s.readReg64 .x17
  let m := s.mem.write32 (out + 8#64) ((s.readReg64 .x10).truncate 32)
  let a := (s.setMem m).advancePC
  let b := (a.setMem (pairSpanMemory s)).advancePC
  have f₁ : PairFrame out s.mem m :=
    PairFrame.write32 s.mem 8 ((s.readReg64 .x10).truncate 32) (by decide)
  have f₂ : PairFrame out m (pairSpanMemory s) :=
    PairFrame.write32 m 12 ((s.readReg64 .x11).truncate 32) (by decide)
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    simp [a, State.setMem, pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (site + 2)) := by
    change a.pc + 4#64 = _
    rw [apc, show 4 * (site + 2) = 4 * (site + 1) + 4 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
  have sa : Step (program base target) s a := storePair32 (by omega) wa pc live loaded writeOffset
  have sb : Step (program base target) a b := by
    have grant : a.mem.canWrite (a.readReg64 .x17 + 12#64) 4 = true := (f₁.canWrite 4).trans writeWidth
    have loadA : (program base target).CodeLoaded a.mem := loadedAfterPairFrame loaded f₁ apart
    have runA : a.status = .Running := live
    have step := storePair32 (by omega) wb apc runA loadA grant
    exact step
  have eq : b = (s.setMem (pairSpanMemory s)).setPC (base + BitVec.ofNat 64 (4 * (site + 2))) := by
    change (s.setMem (pairSpanMemory s)).setPC b.pc = _
    rw [bpc]
  exact ⟨eq ▸ (show Steps (program base target) s b from .step sa (.step sb (.refl b))), f₁.trans f₂⟩

/-- Publish a byte-string value's payload span and proceed to key dispatch. -/
theorem pairStringSpan_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x220) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (apart : ∀ i < (program base target).code.length,
      ¬Within (s.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i))
    (writeOffset : s.mem.canWrite (s.readReg64 .x17 + 8#64) 4 = true)
    (writeWidth : s.mem.canWrite (s.readReg64 .x17 + 12#64) 4 = true) :
    Steps (program base target) s ((s.setMem (pairSpanMemory s)).setPC (base + 0x228)) := by
  have wa : instruction base target 136 = some (.str .W32 .x10 (.Offset .x17 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 137 = some (.str .W32 .x11 (.Offset .x17 12)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  exact (pairSpanStores (by decide) wa wb pc live loaded apart writeOffset writeWidth).1

def pairListSpan (base : BitVec 64) (s : State) : State :=
  let header := s.readReg64 .x9
  let a := (s.writeReg64 .x10 (s.readReg64 .x10 - header)).writeReg64 .x11 (s.readReg64 .x11 + header)
  (a.setMem (pairSpanMemory a)).setPC (base + 0x3b0)

/-- Publish a list value with its header included, then skip the
byte-string-only dispatch before the common pair advancement. -/
theorem pairListSpan_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x20c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (apart : ∀ i < (program base target).code.length,
      ¬Within (s.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i))
    (writeOffset : s.mem.canWrite (s.readReg64 .x17 + 8#64) 4 = true)
    (writeWidth : s.mem.canWrite (s.readReg64 .x17 + 12#64) 4 = true) :
    Steps (program base target) s (pairListSpan base s) := by
  let header := s.readReg64 .x9
  let a := (s.writeReg64 .x10 (s.readReg64 .x10 - header)).advancePC
  let b := (a.writeReg64 .x11 (s.readReg64 .x11 + header)).advancePC
  let c := (b.setMem (pairSpanMemory b)).setPC (base + 0x21c)
  have wa : instruction base target 131 = some (.addSubShift .W64 .SUB .x10 .x10 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 132 = some (.addSubShift .W64 .ADD .x11 .x11 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wx : instruction base target 133 = some (.str .W32 .x10 (.Offset .x17 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wy : instruction base target 134 = some (.str .W32 .x11 (.Offset .x17 12)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 135 = some (.b 0x194) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x210 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x214 := by simp [b, apc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, Crypto.ARM64.Imported.addWithCarry64_sub, a, header] using
      stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have a11 : a.readReg64 .x11 = s.readReg64 .x11 := by
      simp (config := {decide := true}) [a, Reg.x10, Reg.x11]
    have a9 : a.readReg64 .x9 = header := by
      simp (config := {decide := true}) [a, header, Reg.x9, Reg.x10]
    have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
      simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, a11, a9, add, b] using stepLoaded (by decide) wb apc loaded live
  have b17 : b.readReg64 .x17 = s.readReg64 .x17 := by
    simp (config := {decide := true}) [b, a, Reg.x10, Reg.x11, Reg.x17]
  have newApart : ∀ i < (program base target).code.length,
      ¬Within (b.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i) := by
    rwa [b17]
  have bo : b.mem.canWrite (b.readReg64 .x17 + 8#64) 4 = true := by
    have grant : s.mem.canWrite (b.readReg64 .x17 + 8#64) 4 = true := b17.symm ▸ writeOffset
    exact grant
  have bw : b.mem.canWrite (b.readReg64 .x17 + 12#64) 4 = true := by
    have grant : s.mem.canWrite (b.readReg64 .x17 + 12#64) 4 = true := b17.symm ▸ writeWidth
    exact grant
  have lb : (program base target).CodeLoaded b.mem := loaded
  have rb : b.status = .Running := live
  obtain ⟨stores, frame⟩ := pairSpanStores (by decide) wx wy bpc rb lb newApart bo bw
  have st : Step (program base target) c (pairListSpan base s) := by
    have cpc : c.pc = base + 0x21c := rfl
    have step := stepLoaded (by decide) wt cpc (loadedAfterPairFrame loaded frame newApart) live
    change Step (program base target) c (c.setPC (c.pc + 0x194)) at step
    rw [cpc, BitVec.add_assoc] at step
    exact step
  exact .step sa (.step sb (appendSteps stores (.step st (.refl _))))


theorem pairWritePrefix_frame (base : BitVec 64) (s : State) :
    PairFrame (s.readReg64 .x17) s.mem (pairWritePrefix base s).mem := by
  dsimp only [pairWritePrefix, State.setMem, State.setPC]
  have first := PairFrame.write32 (out := s.readReg64 .x17) s.mem 0
    ((s.readReg64 .x14 - s.readReg64 .x22).truncate 32) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  exact first.trans ((PairFrame.write32 _ 4 _ (by decide)).trans (PairFrame.write32 _ 16 _ (by decide)))

theorem pairSpanMemory_frame (s : State) :
    PairFrame (s.readReg64 .x17) s.mem (pairSpanMemory s) :=
  (PairFrame.write32 _ 8 _ (by decide)).trans (PairFrame.write32 _ 12 _ (by decide))

end Discv5.ENRDecode.ARM64
