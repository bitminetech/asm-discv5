import ImportedProofs.Discv5PacketDecode.ARM64.RecordSetup

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

theorem compare_immediate_effect (s : State) (r : Reg) (n : BitVec 12) :
    execute (cmpImmediate r n) s = compareLength s (s.readReg64 r) (n.zeroExtend 64) := rfl

theorem cmp_branch {base copy ctr loadBE : Addr} {calls : CallWords} {s : State} {i : Nat}
    {r : Reg} {num : BitVec 12} {cond : CondCode} {delta : Addr} {taken : Prop} [Decidable taken]
    (pc : s.pc = base + BitVec.ofNat 64 i) (fit : i + 4 < 2^64)
    (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (cmp : decodeAt (fun addr => program addr calls) i = some (cmpImmediate r num))
    (branch : decodeAt (fun addr => program addr calls) (i + 4) = some (.bCond cond delta))
    (when : ConditionHolds cond
      (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 r) (num.zeroExtend 64)) = decide taken) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length = 2 ∧
      GuardFrame s t ∧
      t.pc = (if taken then base + (BitVec.ofNat 64 (i + 4) + delta) else base + BitVec.ofNat 64 (i + 8)) ∧ events = comparisonTrace s.pc s.sp t.pc := by
  obtain ⟨events, run, len, exactTrace⟩ := compare_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc fit rfl code live cmp branch (by rfl) (by rfl) (compare_immediate_effect s r num) (by rfl) when
  refine ⟨_, events, run, len, compare_exit_frame _ _ _ _ _ _, ?_, exactTrace⟩
  change (if taken then base + BitVec.ofNat 64 (i + 4) + delta else base + BitVec.ofNat 64 (i + 4 + 4)) = _
  rw [BitVec.add_assoc, Nat.add_assoc]

def authDispatchOffset (flag count : Addr) : Nat :=
  if flag = 0#64 then if count = 32#64 then 416 else 612
  else if flag = 1#64 then if count = 24#64 then 452 else 612
  else if flag = 2#64 ∧ 131 ≤ count.toNat then 504 else 612

def authDispatchTrace (base sp flag count : Addr) : List InstructionObservation :=
  let target := base + BitVec.ofNat 64 (authDispatchOffset flag count)
  if flag = 0#64 then
    comparisonTrace (base + 400#64) sp (base + 408#64) ++
    comparisonTrace (base + 408#64) sp target
  else if flag = 1#64 then
    comparisonTrace (base + 400#64) sp (base + 436#64) ++
    comparisonTrace (base + 436#64) sp (base + 444#64) ++
    comparisonTrace (base + 444#64) sp target
  else
    comparisonTrace (base + 400#64) sp (base + 436#64) ++
    comparisonTrace (base + 436#64) sp (base + 488#64) ++
    (if flag = 2#64 then
      comparisonTrace (base + 488#64) sp (base + 496#64) ++
      comparisonTrace (base + 496#64) sp target
    else comparisonTrace (base + 488#64) sp target)

theorem auth_dispatch_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 400#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length ≤ 8 ∧
      GuardFrame s t ∧ t.pc = base + BitVec.ofNat 64 (authDispatchOffset (s.readReg64 .x25) (s.readReg64 .x26)) ∧
      events = authDispatchTrace base s.sp (s.readReg64 .x25) (s.readReg64 .x26) := by
  let flag := s.readReg64 .x25
  let n := s.readReg64 .x26
  obtain ⟨u, first, run, steps, frame, path, trace₀⟩ := cmp_branch (copy := copy) (ctr := ctr) (loadBE := loadBE)
    (i := 400) (r := .x25) (num := 0) (cond := .NE) (delta := 32#64) pc (by decide) code live
    (by rfl) (by rfl) (comparison_ne flag 0#64)
  have r1 : u.readReg64 .x25 = flag := frame.reg .x25 (by decide)
  have n1 : u.readReg64 .x26 = n := frame.reg .x26 (by decide)
  by_cases zero : flag = 0#64
  · have uPC : u.pc = base + 408#64 := by simpa [zero] using path
    obtain ⟨t, tail, suffix, length, preserves, next, traceEnd⟩ := cmp_branch (copy := copy) (ctr := ctr) (loadBE := loadBE)
      (i := 408) (r := .x26) (num := 32) (cond := .NE) (delta := 200#64)
      uPC (by decide) (run.keeps_code code) (frame.live.trans live) (by rfl) (by rfl)
      (by rw [n1]; exact comparison_ne n 32#64)
    have outPC : t.pc = base + BitVec.ofNat 64 (authDispatchOffset flag n) := by
      by_cases valid : n = 32#64 <;> simpa [authDispatchOffset, zero, valid] using next
    refine ⟨t, _, run.append suffix, by simp [steps, length], frame.trans preserves, outPC, ?_⟩
    change first ++ tail = authDispatchTrace base s.sp flag n
    simp only [authDispatchTrace, zero, ↓reduceIte, trace₀, traceEnd, pc, uPC, frame.stack, outPC]
  · have uPC : u.pc = base + 436#64 := by simpa [zero] using path
    obtain ⟨v, second, middle, cost, stable, choose, trace₁⟩ := cmp_branch (copy := copy) (ctr := ctr) (loadBE := loadBE)
      (i := 436) (r := .x25) (num := 1) (cond := .NE) (delta := 48#64)
      uPC (by decide) (run.keeps_code code) (frame.live.trans live) (by rfl) (by rfl)
      (by rw [r1]; exact comparison_ne flag 1#64)
    have ran := run.append middle
    have keep := frame.trans stable
    have r2 : v.readReg64 .x25 = flag := keep.reg .x25 (by decide)
    have n2 : v.readReg64 .x26 = n := keep.reg .x26 (by decide)
    by_cases one : flag = 1#64
    · have vPC : v.pc = base + 444#64 := by simpa [one] using choose
      obtain ⟨t, tail, suffix, length, preserves, next, traceEnd⟩ := cmp_branch (copy := copy) (ctr := ctr) (loadBE := loadBE)
        (i := 444) (r := .x26) (num := 24) (cond := .NE) (delta := 164#64)
        vPC (by decide) (ran.keeps_code code) (keep.live.trans live) (by rfl) (by rfl)
        (by rw [n2]; exact comparison_ne n 24#64)
      have outPC : t.pc = base + BitVec.ofNat 64 (authDispatchOffset flag n) := by
        by_cases valid : n = 24#64 <;> simpa [authDispatchOffset, zero, one, valid] using next
      refine ⟨t, _, ran.append suffix, by simp [steps, cost, length], keep.trans preserves, outPC, ?_⟩
      change (first ++ second) ++ tail = authDispatchTrace base s.sp flag n
      simp only [authDispatchTrace, one, ↓reduceIte, trace₀, trace₁, traceEnd, pc,
        uPC, vPC, frame.stack, keep.stack, outPC]
      rfl
    · have vPC : v.pc = base + 488#64 := by simpa [one] using choose
      obtain ⟨w, third, handshake, handCost, handFrame, check, trace₂⟩ := cmp_branch
        (copy := copy) (ctr := ctr) (loadBE := loadBE)
        (i := 488) (r := .x25) (num := 2) (cond := .NE) (delta := 120#64)
        vPC (by decide) (ran.keeps_code code) (keep.live.trans live) (by rfl) (by rfl)
        (by rw [r2]; exact comparison_ne flag 2#64)
      have throughTag := ran.append handshake
      have saved := keep.trans handFrame
      by_cases two : flag = 2#64
      · have wPC : w.pc = base + 496#64 := by simpa [two] using check
        obtain ⟨t, tail, suffix, length, persists, next, traceEnd⟩ := cmp_branch
          (copy := copy) (ctr := ctr) (loadBE := loadBE)
          (i := 496) (r := .x26) (num := 131) (cond := .CC) (delta := 112#64)
          wPC (by decide) (throughTag.keeps_code code) (saved.live.trans live) (by rfl) (by rfl)
          (by rw [saved.reg .x26 (by decide)]; exact comparison_lo n 131#64)
        have outPC : t.pc = base + BitVec.ofNat 64 (authDispatchOffset flag n) := by
          by_cases valid : 131 ≤ n.toNat
          · simpa [authDispatchOffset, zero, one, two, valid, Nat.not_lt.mpr valid] using next
          · simpa [authDispatchOffset, zero, one, two, valid, Nat.lt_of_not_ge valid] using next
        refine ⟨t, _, throughTag.append suffix, by simp [steps, cost, handCost, length],
          saved.trans persists, outPC, ?_⟩
        change ((first ++ second) ++ third) ++ tail = authDispatchTrace base s.sp flag n
        simp only [authDispatchTrace, two, ↓reduceIte, trace₀, trace₁, trace₂, traceEnd, pc,
          uPC, vPC, wPC, frame.stack, keep.stack, saved.stack, outPC, List.append_assoc]
        rfl
      · have outPC : w.pc = base + BitVec.ofNat 64 (authDispatchOffset flag n) := by
          simpa [authDispatchOffset, zero, one, two] using check
        refine ⟨w, _, throughTag, by simp [steps, cost, handCost], saved, outPC, ?_⟩
        change (first ++ second) ++ third = authDispatchTrace base s.sp flag n
        simp only [authDispatchTrace, zero, one, two, ↓reduceIte, trace₀, trace₁, trace₂, pc,
          uPC, vPC, frame.stack, keep.stack, outPC]

end Discv5.PacketDecode.ARM64
