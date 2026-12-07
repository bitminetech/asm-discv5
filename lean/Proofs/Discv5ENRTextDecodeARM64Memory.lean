import Proofs.Discv5ENRTextDecodeARM64Step

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)
open Discv5.Zero.ARM64 (Within)

theorem load64 {s : State} {base : Address} {i j : Fin 104}
    (start : Cursor base i s) (dst src : BitVec 5) (off : Address)
    (instruction : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off))
    (advance : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (allowed : writable dst)
    (addr : Address) (pointer : reg s src + off = addr) (readable : s.mem.canRead addr 8 = true) :
    let t := set s dst (s.mem.read64 addr) (sitePC base j)
    Retires base s [read base (4 * i.val) addr 8] t ∧ Cursor base j t := by
  have frame := set_frame s dst (s.mem.read64 addr) (sitePC base j) allowed
  refine ⟨retire_at start.loaded start.running i start.pc ?_ frame rfl ?_,
    ⟨start.loaded, start.running, rfl⟩⟩
  · rw [instruction]
    unfold read
    change Access.mk s.pc (some (reg s src + off, 8)) none = _
    rw [pointer, start.pc]
    rfl
  · rw [instruction]
    have access : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true := pointer ▸ readable
    have loaded := Discv5.IPLAN.ARM64.ldr64_effect base s dst src off access
    rw [show (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s = _ from loaded]
    change set s dst (s.mem.read64 (reg s src + off)) (s.pc + 4#64) = _
    rw [pointer, start.pc, site_add _ _ _ _ advance]

theorem prefix_load {s : State} {base : Address} (start : Cursor base 7 s)
    (addr : Address) (pointer : reg s 2 = addr) (readable : s.mem.canRead addr 4 = true) :
    let t := set (s.writeReg64 .x2 (addr + 4#64)) 10 ((s.mem.read32 addr).zeroExtend 64) (sitePC base 8)
    Retires base s [read base 28 addr 4] t ∧ Cursor base 8 t := by
  have addrFrame : Preserves s (s.writeReg64 .x2 (addr + 4#64)) :=
    set_frame s 2 (addr + 4#64) s.pc (by unfold writable; decide)
  have frame := addrFrame.trans (set_frame _ 10 ((s.mem.read32 addr).zeroExtend 64) (sitePC base 8) (by unfold writable; decide))
  refine ⟨retire_at start.loaded start.running 7 start.pc ?_ frame rfl ?_,
    ⟨start.loaded, start.running, rfl⟩⟩
  · change Access.mk s.pc (some (reg s 2, 4)) none = _
    rw [pointer,start.pc]
    rfl
  · have atAddr : s.readReg64 .x2 = addr := pointer
    have advance : s.pc + 4#64 = sitePC base 8 := by
      rw [start.pc,site_add base 7 8 4#64 rfl]
    change execLdr .W32 .W32 false (.gpr 10) (.PostIndex .x2 4) s = _
    simp [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, atAddr,
      readable, Memory.readSized, State.writeReg, State.writeReg64, State.advancePC, State.setPC, set,
      advance, BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]

theorem validate_load {s : State} {base : Address} (start : Cursor base 21 s)
    (addr : Address) (pointer : reg s 2 + reg s 10 = addr) (readable : s.mem.canRead addr 1 = true) :
    let t := set s 11 ((s.mem.read8 addr).zeroExtend 64) (sitePC base 22)
    Retires base s [read base 84 addr 1] t ∧ Cursor base 22 t := by
  refine ⟨retire_at start.loaded start.running 21 start.pc ?_ (set_frame _ _ _ _ (by unfold writable; decide)) rfl ?_,
    ⟨start.loaded, start.running, rfl⟩⟩
  · change Access.mk s.pc (some (reg s 2 + reg s 10, 1)) none = _
    rw [pointer,start.pc]
    rfl
  · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 11) (.RegOffset .x2 (.gpr 10) .UXTX 0)) s = _
    have advance : s.pc + 4#64 = sitePC base 22 := by rw [start.pc,site_add base 21 22 4#64 rfl]
    have address : s.readReg64 .x2 + s.readReg64 (.gpr 10#5) = addr := pointer
    have value : s.mem.read8 (reg s 2 + reg s 10) = s.mem.read8 addr := congrArg s.mem.read8 pointer
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, extendVal, readable, Memory.readSized, State.writeReg, State.writeReg64, State.advancePC, State.setPC, set,
      address, advance, BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]

theorem decode_load {s : State} {base : Address} (start : Cursor base 51 s)
    (addr : Address) (pointer : reg s 2 = addr) (readable : s.mem.canRead addr 1 = true) :
    let t := set (s.writeReg64 .x2 (addr + 1#64)) 10 ((s.mem.read8 addr).zeroExtend 64) (sitePC base 52)
    Retires base s [read base 204 addr 1] t ∧ Cursor base 52 t := by
  have addrFrame : Preserves s (s.writeReg64 .x2 (addr + 1#64)) :=
    set_frame s 2 (addr + 1#64) s.pc (by unfold writable; decide)
  have frame := addrFrame.trans (set_frame _ 10 ((s.mem.read8 addr).zeroExtend 64) (sitePC base 52) (by unfold writable; decide))
  refine ⟨retire_at start.loaded start.running 51 start.pc ?_ frame rfl ?_,
    ⟨start.loaded, start.running, rfl⟩⟩
  · change Access.mk s.pc (some (reg s 2, 1)) none = _
    rw [pointer,start.pc]
    rfl
  · have atAddr : s.readReg64 .x2 = addr := pointer
    have advance : s.pc + 4#64 = sitePC base 52 := by
      rw [start.pc,site_add base 51 52 4#64 rfl]
    change execLdr .W32 .B8 false (.gpr 10) (.PostIndex .x2 1) s = _
    simp [execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, atAddr,
      readable, Memory.readSized, State.writeReg, State.writeReg64, State.advancePC, State.setPC, set,
      advance, BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]

theorem byte_store {s : State} {base : Address} (start : Cursor base 76 s)
    (addr : Address) (pointer : reg s 4 = addr) (allowed : s.mem.canWrite addr 1 = true)
    (image : ImageLoaded base (s.mem.write8 addr ((reg s 10).truncate 8))) :
    let byte := (reg s 10).truncate 8
    let t := set (s.setMem (s.mem.write8 addr byte)) 4 (addr + 1#64) (sitePC base 77)
    Retires base s [write base 304 addr 1 (byte.zeroExtend 64)] t ∧ Cursor base 77 t := by
  have memFrame : Preserves s (s.setMem (s.mem.write8 addr ((reg s 10).truncate 8))) :=
    ⟨rfl, fun _ _ => rfl⟩
  have frame := memFrame.trans (set_frame _ 4 (addr + 1#64) (sitePC base 77) (by unfold writable; decide))
  refine ⟨retire_at start.loaded start.running 76 start.pc ?_ frame ?_ ?_,
    ⟨image, start.running, rfl⟩⟩
  · change Access.mk s.pc none (some (reg s 4, 1, (reg s 10).truncate 8 |>.zeroExtend 64)) = _
    rw [pointer,start.pc]
    rfl
  · change s.mem.write8 addr ((reg s 10).truncate 8) =
      s.mem.write8 addr (((reg s 10).truncate 8 |>.zeroExtend 64).truncate 8)
    simp [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]
  · change (if !s.mem.canWrite (reg s 4) 1 then _ else _) = _
    rw [show s.mem.canWrite _ _ = true from pointer.symm ▸ allowed]
    change set (s.setMem (s.mem.write8 (reg s 4) ((reg s 10).truncate 8))) 4 (reg s 4 + 1#64) (s.pc + 4#64) = _
    rw [pointer,start.pc,site_add base 76 77 4#64 rfl]

theorem word_store {s : State} {base : Address} {i j : Fin 104}
    (start : Cursor base i s) (off : Address)
    (instruction : instructions[i.val]! = .str .X64 (.gpr 9) (.Offset .x1 off))
    (advance : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (addr : Address) (pointer : reg s 1 + off = addr) (allowed : s.mem.canWrite addr 8 = true)
    (image : ImageLoaded base (s.mem.write64 addr (reg s 9))) :
    let t := (s.setMem (s.mem.write64 addr (reg s 9))).setPC (sitePC base j)
    Retires base s [write base (4 * i.val) addr 8 (reg s 9)] t ∧ Cursor base j t := by
  refine ⟨retire_at start.loaded start.running i start.pc ?_ ⟨rfl, fun _ _ => rfl⟩ rfl ?_,
    ⟨image, start.running, rfl⟩⟩
  · rw [instruction]
    change Access.mk s.pc none (some (reg s 1 + off, 8, reg s 9)) = _
    rw [pointer,start.pc]
    rfl
  · rw [instruction]
    change (if !s.mem.canWrite (reg s 1 + off) 8 then _ else _) = _
    rw [show s.mem.canWrite _ _ = true from pointer.symm ▸ allowed]
    change (s.setMem (s.mem.write64 (reg s 1 + off) (reg s 9))).setPC (s.pc + 4#64) = _
    rw [pointer,start.pc,site_add _ _ _ _ advance]

theorem region_member {r : Region} (valid : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

def Span (r : Region) (addr : Address) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (addr + BitVec.ofNat 64 i)

theorem textBody_span {s : State} (entry : Entry s) : Span (textRegion s) (textStart s) (count s).toNat := by
  intro i hi
  unfold textStart
  rw [BitVec.add_assoc, show offset s = BitVec.ofNat 64 (offset s).toNat by simp, ← BitVec.ofNat_add]
  apply region_member entry.inputExtent
  have h := entry.layout.2
  change _ < (textSize s).toNat
  omega

theorem span_suffix {r : Region} {a : Address} {n : Nat} (h : Span r a (n+1)) :
    Span r (a + 1#64) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (1+i) (by omega)

theorem span_start {r : Region} {a : Address} {n : Nat} (h : Span r a (n+1)) : r.Contains a := by
  simpa using h 0 (by omega)

theorem codeSpan {base : Address} (valid : (⟨base, 416⟩ : Region).Valid) (i : Fin 104) :
    Span ⟨base,416⟩ (sitePC base i) 4 := by
  intro k hk
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_member valid
  have ih := i.isLt
  change _ < 416
  omega

theorem image_after_bytes {base addr : Address} {m : Memory} (loaded : ImageLoaded base m)
    (valid : (⟨base,416⟩ : Region).Valid) (output : Region)
    (apart : (⟨base,416⟩ : Region).Disjoint output) (bytes : List (BitVec 8))
    (writing : Span output addr bytes.length) : ImageLoaded base (m.writeBytes addr bytes) := by
  intro i
  obtain ⟨aligned, executable, value⟩ := loaded i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · have stable (j : Nat) (hj : j < 4) :
        (m.writeBytes addr bytes).cells (sitePC base i + BitVec.ofNat 64 j) =
          m.cells (sitePC base i + BitVec.ofNat 64 j) := by
      apply writeBytes_outside
      rintro ⟨k, hk, same⟩
      have inside := codeSpan valid i j hj
      exact (apart _ inside) (same ▸ writing k hk)
    change (m.writeBytes addr bytes).read32 (sitePC base i) = _
    simp only [Memory.read32, Memory.read8]
    rw [stable 0 (by decide), stable 1 (by decide), stable 2 (by decide), stable 3 (by decide)]
    exact value

theorem word_as_bytes (m : Memory) (a : Address) (v : Address) :
    m.write64 a v = m.writeBytes a ((List.range 8).map (fun i => v.extractLsb' (8*i) 8)) := by
  change m.write64 a v = m.writeBytes a
    [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
      v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]
  unfold Memory.write64
  simp only [Memory.writeBytes, BitVec.add_zero, BitVec.add_assoc]
  rfl


theorem image_after_byte {base addr : Address} {m : Memory} (loaded : ImageLoaded base m)
    (valid : (⟨base,416⟩ : Region).Valid) (output : Region)
    (apart : (⟨base,416⟩ : Region).Disjoint output) (byte : BitVec 8)
    (writing : output.Contains addr) : ImageLoaded base (m.write8 addr byte) :=
  image_after_bytes loaded valid output apart [byte] (by
    intro i hi
    have h : i = 0 := by simp at hi; omega
    subst i
    simpa using writing)

theorem image_after_word {base addr : Address} {m : Memory} (loaded : ImageLoaded base m)
    (valid : (⟨base,416⟩ : Region).Valid) (output : Region)
    (apart : (⟨base,416⟩ : Region).Disjoint output) (word : Address)
    (writing : Span output addr 8) : ImageLoaded base (m.write64 addr word) := by
  rw [word_as_bytes]
  apply image_after_bytes loaded valid output apart
  simpa using writing

theorem byte_keeps_read {m : Memory} {input output : Region} (apart : input.Disjoint output)
    {src addr : Address} (byte : BitVec 8) {n : Nat} (reading : Span input src n)
    (writing : output.Contains addr) : readBytes (m.write8 addr byte) src n = readBytes m src n := by
  apply Discv5.Copy.ARM64.readBytes_outside m addr src [byte] n
  intro a ha hb
  obtain ⟨i, hi, same⟩ := ha
  obtain ⟨j, hj, eq⟩ := hb
  have zero : j = 0 := by simp at hj; omega
  subst j
  apply apart a (same ▸ reading i hi)
  rw [eq]
  simpa using writing

theorem byte_keeps_permission (m : Memory) (p q : Address) (v : BitVec 8) (n : Nat)
    (test : Option Perm → Bool) :
    (m.write8 p v).allPerm test q n = m.allPerm test q n :=
  writeBytes_allPerm m p q [v] test n

end Discv5.ENRTextDecode.ARM64
