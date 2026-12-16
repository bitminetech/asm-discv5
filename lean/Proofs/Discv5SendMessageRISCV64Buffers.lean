import Proofs.Discv5SendMessageRISCV64Edits

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def probeHeaderTrace (base work : Address) : List Access :=
  [mark base 63,
   mark base 64,
   mark base 65,
   mark base 66,
   observe (sitePC base 67) (siteAt 67) (work+13096+BitVec.ofNat 64 16),
   mark base 68,
   observe (sitePC base 69) (siteAt 69) (work+13096+BitVec.ofNat 64 0),
   mark base 70,
   observe (sitePC base 71) (siteAt 71) (work+13096+BitVec.ofNat 64 8)]

def probeHeader (p : Placement) (base work : Address) (s : Machine) :=
  let t64 := advanceData s (sitePC base 64) .x17 12288
  let t65 := advanceData t64 (sitePC base 65) .x17 13096
  let t66 := advanceData t65 (sitePC base 66) .x22 (work+13096)
  let t67 := advanceData t66 (sitePC base 67) .x5 4
  let t68 := storedWord p base 67 t67 (work+13096+BitVec.ofNat 64 16) 4
  let t69 := advanceData t68 (sitePC base 69) .x17 48
  let t70 := storedWord p base 69 t69 (work+13096+BitVec.ofNat 64 0) 48
  let t71 := advanceData t70 (sitePC base 71) .x17 24
  let t72 := storedWord p base 71 t71 (work+13096+BitVec.ofNat 64 8) 24
  t72

theorem probe_header {p : Placement} {base stop work : Address} {s : Machine}
    (grant : HeaderAccess p base stop (work+13096) s)
    (pc : s.regs.get? .PC = some (sitePC base 63))
    (scratch : s.regs.get? .x26 = some work) :
    let t := probeHeader p base work s
    BodyReplay base stop s (probeHeaderTrace base work) t ∧
      HeaderEdits p (work+13096) s t ∧ t.regs.get? .PC = some (sitePC base 72) := by
  let t64 := advanceData s (sitePC base 64) .x17 12288
  let t65 := advanceData t64 (sitePC base 65) .x17 13096
  let t66 := advanceData t65 (sitePC base 66) .x22 (work+13096)
  let t67 := advanceData t66 (sitePC base 67) .x5 4
  let t68 := storedWord p base 67 t67 (work+13096+BitVec.ofNat 64 16) 4
  let t69 := advanceData t68 (sitePC base 69) .x17 48
  let t70 := storedWord p base 69 t69 (work+13096+BitVec.ofNat 64 0) 48
  let t71 := advanceData t70 (sitePC base 71) .x17 24
  let t72 := storedWord p base 71 t71 (work+13096+BitVec.ofNat 64 8) 24
  have h63 : HeaderEdits p (work+13096) s s := .start
  have h64 : HeaderEdits p (work+13096) s t64 := h63.advance _ _ _ rfl
  have r63 : BodyReplay base stop s [mark base 63] t64 :=
    load_upper (grant.region _ h63) 63 64 pc 12288 (fun _ => rfl) rfl rfl
  have h65 : HeaderEdits p (work+13096) s t65 := h64.advance _ _ _ rfl
  have r64 : BodyReplay base stop t64 [mark base 64] t65 := by
    have immediate : t64.regs.get? .x17 = some 12288 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (grant.region _ h64) 64 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (808) 12288 rfl immediate
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  have h66 : HeaderEdits p (work+13096) s t66 := h65.advance _ _ _ rfl
  have r65 : BodyReplay base stop t65 [mark base 65] t66 := by
    have arg : t65.regs.get? .x26 = some work := by
      unfold t65 t64
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact scratch
    have immediate : t65.regs.get? .x17 = some 13096 := advance_value _ _ _ _ (by decide)
    have run := add_registers (grant.region _ h65) 65 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 22) work 13096 rfl arg immediate
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have h67 : HeaderEdits p (work+13096) s t67 := h66.advance _ _ _ rfl
  have r66 : BodyReplay base stop t66 [mark base 66] t67 := by
    have run := add_register_immediate (grant.region _ h66) 66 (read_put _ _ _)
      (.Regidx 0) (.Regidx 5) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have base67 : t67.regs.get? .x22 = some (work+13096) := by
    unfold t67 t66
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible67 : dataRegister t67 (.Regidx 22) = work+13096 := by
    change (t67.regs.get? .x22).getD 0 = _
    rw [base67]
    rfl
  have val67 : t67.regs.get? .x5 = some 4 := advance_value _ _ _ _ (by decide)
  obtain ⟨r67,h68⟩ := h67.store grant 67 (read_put _ _ _)
    (.Regidx 5) (.Regidx 22) 16 16 4 rfl rfl (by decide) (by decide) base67 val67 visible67
  change HeaderEdits p (work+13096) s t68 at h68
  have h69 : HeaderEdits p (work+13096) s t69 := h68.advance _ _ _ rfl
  have r68 : BodyReplay base stop t68 [mark base 68] t69 := by
    have run := add_register_immediate (grant.region _ h68) 68 (store_pc p base 67 68 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 48 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
    exact run
  have base69 : t69.regs.get? .x22 = some (work+13096) := by
    unfold t69 t68 t67 t66
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible69 : dataRegister t69 (.Regidx 22) = work+13096 := by
    change (t69.regs.get? .x22).getD 0 = _
    rw [base69]
    rfl
  have val69 : t69.regs.get? .x17 = some 48 := advance_value _ _ _ _ (by decide)
  obtain ⟨r69,h70⟩ := h69.store grant 69 (read_put _ _ _)
    (.Regidx 17) (.Regidx 22) 0 0 48 rfl rfl (by decide) (by decide) base69 val69 visible69
  change HeaderEdits p (work+13096) s t70 at h70
  have h71 : HeaderEdits p (work+13096) s t71 := h70.advance _ _ _ rfl
  have r70 : BodyReplay base stop t70 [mark base 70] t71 := by
    have run := add_register_immediate (grant.region _ h70) 70 (store_pc p base 69 70 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  have base71 : t71.regs.get? .x22 = some (work+13096) := by
    unfold t71 t70 t69 t68 t67 t66
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible71 : dataRegister t71 (.Regidx 22) = work+13096 := by
    change (t71.regs.get? .x22).getD 0 = _
    rw [base71]
    rfl
  have val71 : t71.regs.get? .x17 = some 24 := advance_value _ _ _ _ (by decide)
  obtain ⟨r71,h72⟩ := h71.store grant 71 (read_put _ _ _)
    (.Regidx 17) (.Regidx 22) 8 8 24 rfl rfl (by decide) (by decide) base71 val71 visible71
  change HeaderEdits p (work+13096) s t72 at h72
  exact ⟨r63.append (r64.append (r65.append (r66.append (r67.append (r68.append (r69.append (r70.append (r71)))))))),
    h72,store_pc p base 71 72 t71 _ _ rfl⟩

def outputHeaderTrace (base work : Address) : List Access :=
  [mark base 80,
   mark base 81,
   mark base 82,
   observe (sitePC base 83) (siteAt 83) (work+6776+BitVec.ofNat 64 16),
   mark base 84,
   observe (sitePC base 85) (siteAt 85) (work+6776+BitVec.ofNat 64 0),
   mark base 86,
   observe (sitePC base 87) (siteAt 87) (work+6776+BitVec.ofNat 64 8)]

def outputHeader (p : Placement) (base work : Address) (s : Machine) :=
  let t81 := advanceData s (sitePC base 81) .x17 8192
  let t82 := advanceData t81 (sitePC base 82) .x17 6776
  let t83 := advanceData t82 (sitePC base 83) .x14 (work+6776)
  let t84 := storedWord p base 83 t83 (work+6776+BitVec.ofNat 64 16) 0
  let t85 := advanceData t84 (sitePC base 85) .x17 1304
  let t86 := storedWord p base 85 t85 (work+6776+BitVec.ofNat 64 0) 1304
  let t87 := advanceData t86 (sitePC base 87) .x17 24
  let t88 := storedWord p base 87 t87 (work+6776+BitVec.ofNat 64 8) 24
  t88

theorem output_header {p : Placement} {base stop work : Address} {s : Machine}
    (grant : HeaderAccess p base stop (work+6776) s)
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (scratch : s.regs.get? .x26 = some work) :
    let t := outputHeader p base work s
    BodyReplay base stop s (outputHeaderTrace base work) t ∧
      HeaderEdits p (work+6776) s t ∧ t.regs.get? .PC = some (sitePC base 88) := by
  let t81 := advanceData s (sitePC base 81) .x17 8192
  let t82 := advanceData t81 (sitePC base 82) .x17 6776
  let t83 := advanceData t82 (sitePC base 83) .x14 (work+6776)
  let t84 := storedWord p base 83 t83 (work+6776+BitVec.ofNat 64 16) 0
  let t85 := advanceData t84 (sitePC base 85) .x17 1304
  let t86 := storedWord p base 85 t85 (work+6776+BitVec.ofNat 64 0) 1304
  let t87 := advanceData t86 (sitePC base 87) .x17 24
  let t88 := storedWord p base 87 t87 (work+6776+BitVec.ofNat 64 8) 24
  have h80 : HeaderEdits p (work+6776) s s := .start
  have h81 : HeaderEdits p (work+6776) s t81 := h80.advance _ _ _ rfl
  have r80 : BodyReplay base stop s [mark base 80] t81 :=
    load_upper (grant.region _ h80) 80 81 pc 8192 (fun _ => rfl) rfl rfl
  have h82 : HeaderEdits p (work+6776) s t82 := h81.advance _ _ _ rfl
  have r81 : BodyReplay base stop t81 [mark base 81] t82 := by
    have immediate : t81.regs.get? .x17 = some 8192 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (grant.region _ h81) 81 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1416) 8192 rfl immediate
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  have h83 : HeaderEdits p (work+6776) s t83 := h82.advance _ _ _ rfl
  have r82 : BodyReplay base stop t82 [mark base 82] t83 := by
    have arg : t82.regs.get? .x26 = some work := by
      unfold t82 t81
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact scratch
    have immediate : t82.regs.get? .x17 = some 6776 := advance_value _ _ _ _ (by decide)
    have run := add_registers (grant.region _ h82) 82 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 14) work 6776 rfl arg immediate
    rw [registerStep,fallPC,pc_add _ 82 83 _ rfl] at run
    exact run
  have base83 : t83.regs.get? .x14 = some (work+6776) := by
    unfold t83
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible83 : dataRegister t83 (.Regidx 14) = work+6776 := by
    change (t83.regs.get? .x14).getD 0 = _
    rw [base83]
    rfl
  obtain ⟨r83,h84⟩ := h83.store grant 83 (read_put _ _ _)
    (.Regidx 0) (.Regidx 14) 16 16 0 rfl rfl (by decide) (by decide) base83 rfl visible83
  change HeaderEdits p (work+6776) s t84 at h84
  have h85 : HeaderEdits p (work+6776) s t85 := h84.advance _ _ _ rfl
  have r84 : BodyReplay base stop t84 [mark base 84] t85 := by
    have run := add_register_immediate (grant.region _ h84) 84 (store_pc p base 83 84 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 1304 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have base85 : t85.regs.get? .x14 = some (work+6776) := by
    unfold t85 t84 t83
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible85 : dataRegister t85 (.Regidx 14) = work+6776 := by
    change (t85.regs.get? .x14).getD 0 = _
    rw [base85]
    rfl
  have val85 : t85.regs.get? .x17 = some 1304 := advance_value _ _ _ _ (by decide)
  obtain ⟨r85,h86⟩ := h85.store grant 85 (read_put _ _ _)
    (.Regidx 17) (.Regidx 14) 0 0 1304 rfl rfl (by decide) (by decide) base85 val85 visible85
  change HeaderEdits p (work+6776) s t86 at h86
  have h87 : HeaderEdits p (work+6776) s t87 := h86.advance _ _ _ rfl
  have r86 : BodyReplay base stop t86 [mark base 86] t87 := by
    have run := add_register_immediate (grant.region _ h86) 86 (store_pc p base 85 86 _ _ _ rfl)
      (.Regidx 0) (.Regidx 17) 24 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    exact run
  have base87 : t87.regs.get? .x14 = some (work+6776) := by
    unfold t87 t86 t85 t84 t83
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have visible87 : dataRegister t87 (.Regidx 14) = work+6776 := by
    change (t87.regs.get? .x14).getD 0 = _
    rw [base87]
    rfl
  have val87 : t87.regs.get? .x17 = some 24 := advance_value _ _ _ _ (by decide)
  obtain ⟨r87,h88⟩ := h87.store grant 87 (read_put _ _ _)
    (.Regidx 17) (.Regidx 14) 8 8 24 rfl rfl (by decide) (by decide) base87 val87 visible87
  change HeaderEdits p (work+6776) s t88 at h88
  exact ⟨r80.append (r81.append (r82.append (r83.append (r84.append (r85.append (r86.append (r87))))))),
    h88,store_pc p base 87 88 t87 _ _ rfl⟩

end Discv5.SendMessage.RISCV64
