import ImportedProofs.Discv5ENRDecode.ARM64DispatchIPv6

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def ipv6FieldMemory (s : State) : Memory :=
  if s.readReg64 .x11 = 16#64 then
    let ip := s.readReg64 .x10
    let out := s.readReg64 .x21
    ((s.mem.write64 (out + 96#64) (s.mem.read64 ip)).write64
      (out + 104#64) (s.mem.read64 (ip + 8#64))).write64
      (out + 120#64) (s.mem.read64 (out + 120#64) ||| 4#64)
  else s.mem

/-- An IPv6 name with an invalid width leaves both the field and presence
word intact. The valid width copies the exact 16 bytes. -/
theorem publishIPv6Field {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x2f8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readValue : s.readReg64 .x11 = 16#64 → s.mem.canRead (s.readReg64 .x10) 16 = true)
    (writeLow : s.mem.canWrite (s.readReg64 .x21 + 96#64) 8 = true)
    (writeHigh : s.mem.canWrite (s.readReg64 .x21 + 104#64) 8 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartIP : ∀ i < (program base target).code.length, ∀ j < 16,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 96#64 + BitVec.ofNat 64 j)
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.mem = ipv6FieldMemory s ∧
      ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a := ipv6ValueWidth base s
  have sa : Steps (program base target) s a := ipv6ValueWidth_steps pc live loaded
  have apc : a.pc = (base + if s.readReg64 .x11 = 16#64 then 0x300 else 0x3b0) := rfl
  by_cases fit : s.readReg64 .x11 = 16#64
  · rw [if_pos fit] at apc
    have read := (Bool.and_eq_true_iff.mp
      ((Discv5.Copy.ARM64.canRead_split s.mem (s.readReg64 .x10) 8 8) ▸ readValue fit))
    obtain ⟨t, atPath, tpc, tl, tsp, tk, tm⟩ :=
      publishIPv6_steps (base := base) (target := target) (s := a)
        apc live loaded read.1 read.2 writeLow writeHigh readHas writeHas apartIP apartHas
    refine ⟨t, appendSteps sa atPath, tpc, tl, tsp, ?_, tk⟩
    exact tm.trans (if_pos fit).symm
  · exact ⟨a, sa, apc.trans (congrArg (base + ·) (if_neg fit)), live, rfl,
      (if_neg fit).symm, fun _ _ _ => rfl⟩

end Discv5.ENRDecode.ARM64
