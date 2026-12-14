import ImportedProofs.Discv5ENRDecode.ARM64DispatchShort

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def isIPv4 (s : State) : Prop :=
  s.readReg32 .x9 = 0x7069#32 ∧ s.readReg64 .x11 = 4#64

private instance (s : State) : Decidable (isIPv4 s) := inferInstanceAs (Decidable (_ ∧ _))

def ipv4FieldMemory (s : State) : Memory :=
  if isIPv4 s then
    let out := s.readReg64 .x21
    (s.mem.write32 (out + 80#64) (s.mem.read32 (s.readReg64 .x10))).write64
      (out + 120#64) (s.mem.read64 (out + 120#64) ||| 1#64)
  else s.mem

/-- The non-identity two-byte path only publishes a four-byte ip value. -/
theorem publishIPv4Field {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x268) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (readValue : s.readReg64 .x11 = 4#64 → s.mem.canRead (s.readReg64 .x10) 4 = true)
    (writeIP : s.mem.canWrite (s.readReg64 .x21 + 80#64) 4 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartIP : ∀ i < (program base target).code.length,
      ¬Discv5.Zero.ARM64.Within (s.readReg64 .x21 + 80#64) 32 (base + BitVec.ofNat 64 i))
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.mem = ipv4FieldMemory s ∧
      ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a := ipv4Gate base s
  let name := (s.mem.read16 (s.readReg64 .x16 + 4#64)).zeroExtend 32
  have ipName : name = 0x7069#32 := by
    dsimp [name]
    rw [x16, table.names.2.2.1]
    decide +kernel
  have grant : s.mem.canRead (s.readReg64 .x16 + 4#64) 2 = true := by
    rw [x16]
    exact table.canRead 4 2 (by decide)
  have sa : Steps (program base target) s a := ipv4Gate_steps pc live loaded grant
  have am : a.mem = s.mem := by unfold a ipv4Gate; dsimp only; split <;> rfl
  have asp : a.sp = s.sp := by unfold a ipv4Gate; dsimp only; split <;> rfl
  have al : a.status = .Running := by unfold a ipv4Gate; dsimp only; split <;> exact live
  have preserve (r : BitVec 5) (n8 : r ≠ 8#5) :
      a.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    unfold a ipv4Gate
    dsimp only
    split <;> simp [State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, n8]
  have apc : a.pc = (base + if isIPv4 s then 0x27c else 0x3b0) := by
    have code : a.pc = if s.readReg32 .x9 = name then
        base + (if s.readReg64 .x11 = 4#64 then 0x27c else 0x3b0) else base + 0x3b0 := by
      unfold a ipv4Gate
      dsimp only
      split
      · rename_i matched
        rw [if_pos (show s.readReg32 .x9 = name from matched)]
        rfl
      · rename_i missed
        rw [if_neg (show s.readReg32 .x9 ≠ name from missed)]
        rfl
    rw [code, ipName]
    by_cases key : s.readReg32 .x9 = 0x7069#32
    · by_cases width : s.readReg64 .x11 = 4#64
      · rw [if_pos key, if_pos width, if_pos (show isIPv4 s from ⟨key, width⟩)]
      · rw [if_pos key, if_neg width, if_neg (show ¬isIPv4 s from fun h => width h.2)]
    · rw [if_neg key, if_neg (show ¬isIPv4 s from fun h => key h.1)]
  by_cases field : isIPv4 s
  · rw [if_pos field] at apc
    have a10 : a.readReg64 .x10 = s.readReg64 .x10 := preserve 10#5 (by decide)
    have a21 : a.readReg64 .x21 = s.readReg64 .x21 := preserve 21#5 (by decide)
    have rValue : a.mem.canRead (a.readReg64 .x10) 4 = true := am.symm ▸ (a10.symm ▸ readValue field.2)
    have wIP : a.mem.canWrite (a.readReg64 .x21 + 80#64) 4 = true := am.symm ▸ (a21.symm ▸ writeIP)
    have rHas : a.mem.canRead (a.readReg64 .x21 + 120#64) 8 = true := am.symm ▸ (a21.symm ▸ readHas)
    have wHas : a.mem.canWrite (a.readReg64 .x21 + 120#64) 8 = true := am.symm ▸ (a21.symm ▸ writeHas)
    have ipApart (i : Nat) (fit : i < (program base target).code.length) :
        ¬Discv5.Zero.ARM64.Within (a.readReg64 .x21 + 80#64) 32 (base + BitVec.ofNat 64 i) :=
      a21.symm ▸ apartIP i fit
    have hasApart (i : Nat) (fit : i < (program base target).code.length) (j : Nat) (small : j < 8) :
        base + BitVec.ofNat 64 i ≠ a.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j :=
      a21.symm ▸ apartHas i fit j small
    obtain ⟨t, atPath, tpc, tl, tsp, tk, tm⟩ := publishIPv4_steps
      (base := base) (target := target) (s := a) apc al (am.symm ▸ loaded)
      rValue wIP rHas wHas ipApart hasApart
    refine ⟨t, appendSteps sa atPath, tpc, tl, tsp.trans asp, ?_,
      fun r n8 n9 => (tk r n9).trans (preserve r n8)⟩
    rw [tm, a10, a21, am]
    exact (if_pos field).symm
  · rw [if_neg field] at apc
    exact ⟨a, sa, apc, al, asp, am.trans (if_neg field).symm, fun r n8 _ => preserve r n8⟩

end Discv5.ENRDecode.ARM64
