import ImportedProofs.Discv5ENRDecode.ARM64DispatchPorts

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def PortSlot.guardPC : PortSlot → BitVec 64
  | .udp4 => 0x2b4
  | .udp6 => 0x330

def portFieldMemory (slot : PortSlot) (s : State) : Memory :=
  if portValueValid s then
    let out := s.readReg64 .x21
    let bytes := Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat
    let value := BitVec.ofNat 64 (Discv5.LoadBE.reference bytes)
    (s.mem.write64 (out + BitVec.ofNat 64 slot.outputOffset) value).write64
      (out + 120#64) (s.mem.read64 (out + 120#64) ||| slot.presence)
  else s.mem

/-- Run a named optional port branch as far as the next pair. Malformed ports
leave the prior output intact. A canonical empty integer publishes port zero. -/
theorem publishPortField {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (slot : PortSlot)
    (pc : s.pc = base + slot.guardPC) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (disp : target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = imm.signExtend 64 <<< 2)
    (image : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (codeExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64)
    (inputExtent : (s.readReg64 .x10).toNat + (s.readReg64 .x11).toNat ≤ 2 ^ 64)
    (readable : Discv5.LoadBE.ARM64.Readable s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat)
    (aligned : s.sp.toNat % 16 = 0)
    (linkAligned : (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0)
    (writePort : s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset) 8 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartPort : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j)
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = 4 ∧ t.mem = portFieldMemory slot s ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 9#5 → r ≠ 30#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let n := (s.readReg64 .x11).toNat
  have first : 0 < n → n ≤ 2 → s.mem.canRead (s.readReg64 .x10) 1 = true := by
    intro positive _
    have h := readable 0 positive
    change s.mem.canRead (s.readReg64 .x10 + 0#64) 1 = true at h
    rwa [BitVec.add_zero] at h
  have gate : ∃ a, Steps (program base target) s a ∧ a.mem = s.mem ∧ a.sp = s.sp ∧
      a.status = .Running ∧ (∀ r : BitVec 5, r ≠ 9#5 → a.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      a.pc = (base + if portValueValid s then BitVec.ofNat 64 (4 * (slot.callSite - 2)) else 0x3b0) := by
    cases slot
    · exact udp4UintGate pc live loaded first
    · exact udp6UintGate pc live loaded first
  obtain ⟨a, sa, am, asp, alive, ak, apc⟩ := gate
  by_cases valid : portValueValid s
  · rw [if_pos valid] at apc
    have natural : BitVec.ofNat 64 n = s.readReg64 .x11 := by
      exact BitVec.ofNat_toNat 64 (s.readReg64 .x11)
    have count : a.readReg64 .x11 = BitVec.ofNat 64 n :=
      (ak 11#5 (by decide)).trans natural.symm
    have a10 : a.readReg64 .x10 = s.readReg64 .x10 := ak 10#5 (by decide)
    have alo : (a.readReg64 .x10).toNat + n ≤ 2 ^ 64 := a10.symm ▸ inputExtent
    have ar : Discv5.LoadBE.ARM64.Readable a.mem (a.readReg64 .x10) n :=
      am.symm ▸ (a10.symm ▸ readable)
    have aa : a.sp.toNat % 16 = 0 := asp.symm ▸ aligned
    obtain ⟨b, ab, bpc, bl, bm, bsp, value, bk⟩ :=
      runPortLoad (base := base) (target := target) (s := a) (imm := imm) (n := n) slot
        apc alive (am.symm ▸ loaded) disp valid.1 count (am.symm ▸ image) codeExtent alo ar aa linkAligned
    have mem := bm.trans am
    have b21 : b.readReg64 .x21 = s.readReg64 .x21 :=
      (bk 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ak 21#5 (by decide))
    have bLoaded : (program base target).CodeLoaded b.mem := mem.symm ▸ loaded
    have bWritePort : b.mem.canWrite (b.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset) 8 = true := by
      rw [mem, b21]
      exact writePort
    have bReadHas : b.mem.canRead (b.readReg64 .x21 + 120#64) 8 = true := by
      rw [mem, b21]
      exact readHas
    have bWriteHas : b.mem.canWrite (b.readReg64 .x21 + 120#64) 8 = true := by
      rw [mem, b21]
      exact writeHas
    have bApartPort (i : Nat) (fit : i < (program base target).code.length) (j : Nat) (small : j < 8) :
        base + BitVec.ofNat 64 i ≠ b.readReg64 .x21 + BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j :=
      fun h => apartPort i fit j small (h.trans (congrArg (fun out => out +
        BitVec.ofNat 64 slot.outputOffset + BitVec.ofNat 64 j) b21))
    have bApartHas (i : Nat) (fit : i < (program base target).code.length) (j : Nat) (small : j < 8) :
        base + BitVec.ofNat 64 i ≠ b.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j :=
      fun h => apartHas i fit j small (h.trans (congrArg (fun out => out + 120#64 + BitVec.ofNat 64 j) b21))
    obtain ⟨t, bt, tpc, tl, tsp, status, tk, tm⟩ :=
      publishPort_steps (base := base) (target := target) (s := b) slot bpc bl bLoaded
        bWritePort bReadHas bWriteHas bApartPort bApartHas
    refine ⟨t, appendSteps (appendSteps sa ab) bt, tpc, tl, tsp.trans (bsp.trans asp), status, ?_, ?_⟩
    · rw [tm, mem, b21, value, am, a10]
      simp only [portFieldMemory, if_pos valid]
      rfl
    · intro r n0 n1 n2 n3 n9 n30
      exact (tk r n0 n9).trans ((bk r n0 n1 n2 n3 n30).trans (ak r n9))
  · rw [if_neg valid] at apc
    refine ⟨a, sa, apc, alive, asp, (ak 0#5 (by decide)).trans status, ?_, ?_⟩
    · simpa only [portFieldMemory, if_neg valid] using am
    · exact fun r _ _ _ _ n9 _ => ak r n9

end Discv5.ENRDecode.ARM64
