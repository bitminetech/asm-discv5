import Proofs.Discv5OnFindNodeRISCV64Arithmetic
namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginSelectTrace (base : Address) := [mark base 62,
  mark base 63]

def beginSelectState (base : Address) (s : Machine) :=
  let t63 := advanceData s (sitePC base 63) .x21 0
  let t64 := advanceData t63 (sitePC base 64) .x25 0
  t64

theorem beginSelect_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62)) :
    BodyReplay base stop s (beginSelectTrace base) (beginSelectState base s) ∧
      Kept s (beginSelectState base s) := by
  let t63 := advanceData s (sitePC base 63) .x21 0
  let t64 := advanceData t63 (sitePC base 64) .x25 0
  have k63 : Kept s t63 := advance_kept (.refl s) _ _ _ rfl
  have k64 : Kept s t64 := advance_kept k63 _ _ _ rfl
  have r62 : BodyReplay base stop s [mark base 62] t63 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 62 pc
      (.Regidx 0) (.Regidx 21) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 62 63 _ rfl] at run
    exact run
  have r63 : BodyReplay base stop t63 [mark base 63] t64 := by
    have run := add_register_immediate (region _ k63 rfl) 63 (read_put _ _ _)
      (.Regidx 0) (.Regidx 25) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at run
    exact run
  exact ⟨r62.append (r63),k64⟩

def nextDistanceTrace (base v26 v25 : Address) := [mark base 67,
  mark base 68,
  mark base 69,
  mark base 70,
  mark base 71,
  observe (sitePC base 72) (siteAt 72) (((v26 + 13280) + (v25 <<< 3)) + 0#64),
  mark base 73]

def nextDistanceState (base v26 v25 word : Address) (s : Machine) :=
  let t68 := advanceData s (sitePC base 68) .x17 12288
  let t69 := advanceData t68 (sitePC base 69) .x17 13280
  let t70 := advanceData t69 (sitePC base 70) .x5 (v26 + 13280)
  let t71 := advanceData t70 (sitePC base 71) .x6 (v25 <<< 3)
  let t72 := advanceData t71 (sitePC base 72) .x5 ((v26 + 13280) + (v25 <<< 3))
  let t73 := advanceData t72 (sitePC base 73) .x22 word
  let t74 := advanceData t73 (sitePC base 74) .x25 (v25 + 1)
  t74

theorem nextDistance_run {p : Placement} {s : Machine} {base stop v26 v25 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg25 : s.regs.get? .x25 = some v25)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (((v26 + 13280) + (v25 <<< 3)) + 0#64))
    (data : mappedBytes (view p s) (((v26 + 13280) + (v25 <<< 3)) + 0#64) 8 = word) :
    BodyReplay base stop s (nextDistanceTrace base v26 v25) (nextDistanceState base v26 v25 word s) ∧
      Kept s (nextDistanceState base v26 v25 word s) := by
  let t68 := advanceData s (sitePC base 68) .x17 12288
  let t69 := advanceData t68 (sitePC base 69) .x17 13280
  let t70 := advanceData t69 (sitePC base 70) .x5 (v26 + 13280)
  let t71 := advanceData t70 (sitePC base 71) .x6 (v25 <<< 3)
  let t72 := advanceData t71 (sitePC base 72) .x5 ((v26 + 13280) + (v25 <<< 3))
  let t73 := advanceData t72 (sitePC base 73) .x22 word
  let t74 := advanceData t73 (sitePC base 74) .x25 (v25 + 1)
  have k68 : Kept s t68 := advance_kept (.refl s) _ _ _ rfl
  have k69 : Kept s t69 := advance_kept k68 _ _ _ rfl
  have k70 : Kept s t70 := advance_kept k69 _ _ _ rfl
  have k71 : Kept s t71 := advance_kept k70 _ _ _ rfl
  have k72 : Kept s t72 := advance_kept k71 _ _ _ rfl
  have k73 : Kept s t73 := advance_kept k72 _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have r67 : BodyReplay base stop s [mark base 67] t68 := by
    have run := upper_register (region _ (.refl s) rfl) 67 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 67 68 _ rfl] at run
    exact run
  have r68 : BodyReplay base stop t68 [mark base 68] t69 := by
    have h17 : t68.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k68 rfl) 68 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (992) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
    exact run
  have r69 : BodyReplay base stop t69 [mark base 69] t70 := by
    have h26 : t69.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t69.regs.get? .x17 = some 13280 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k69 rfl) 69 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) v26 13280 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 69 70 _ rfl] at run
    exact run
  have r70 : BodyReplay base stop t70 [mark base 70] t71 := by
    have h25 : t70.regs.get? .x25 = some v25 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg25)))
    have run := shift_left_3 (region _ k70 rfl) 70 (read_put _ _ _)
      (.Regidx 25) (.Regidx 6) v25 rfl h25
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  have r71 : BodyReplay base stop t71 [mark base 71] t72 := by
    have h5 : t71.regs.get? .x5 = some (v26 + 13280) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have h6 : t71.regs.get? .x6 = some (v25 <<< 3) :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k71 rfl) 71 (read_put _ _ _)
      (.Regidx 6) (.Regidx 5) (.Regidx 5) (v26 + 13280) (v25 <<< 3) rfl h5 h6
    rw [registerStep,fallPC,pc_add _ 71 72 _ rfl] at run
    exact run
  have r72 : BodyReplay base stop t72 [observe (sitePC base 72) (siteAt 72) (((v26 + 13280) + (v25 <<< 3)) + 0#64)] t73 := by
    have h5 : t72.regs.get? .x5 = some ((v26 + 13280) + (v25 <<< 3)) :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t72 (siteAt 72) = (((v26 + 13280) + (v25 <<< 3)) + 0#64) := by
      change (t72.regs.get? .x5).getD 0 + 0#64 = _
      rw [h5]
      rfl
    have input := grant _ (kept_put k72 .nextPC (fallPC base 72) rfl) rfl
    have path := load_dword (region _ k72 rfl) 72 (read_put _ _ _) (.Regidx 5) (.Regidx 22) 0 ((v26 + 13280) + (v25 <<< 3)) rfl h5 input
    have loaded : mappedBytes (view p t72) (((v26 + 13280) + (v25 <<< 3)) + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 72 73 _ rfl] at path
    exact path
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have h25 : t73.regs.get? .x25 = some v25 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg25))))))
    have run := add_register_immediate (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 25) (.Regidx 25) (1) v25 rfl h25
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  exact ⟨r67.append (r68.append (r69.append (r70.append (r71.append (r72.append (r73)))))),k74⟩

def selfAddressTrace (base : Address) := [mark base 75,
  mark base 76,
  mark base 77,
  mark base 78,
  mark base 79]

def selfAddressState (base v26 v21 : Address) (s : Machine) :=
  let t76 := advanceData s (sitePC base 76) .x17 12288
  let t77 := advanceData t76 (sitePC base 77) .x17 13408
  let t78 := advanceData t77 (sitePC base 78) .x5 (v26 + 13408)
  let t79 := advanceData t78 (sitePC base 79) .x6 (v21 <<< 3)
  let t80 := advanceData t79 (sitePC base 80) .x5 ((v26 + 13408) + (v21 <<< 3))
  t80

theorem selfAddress_run {p : Placement} {s : Machine} {base stop v26 v21 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg21 : s.regs.get? .x21 = some v21) :
    BodyReplay base stop s (selfAddressTrace base) (selfAddressState base v26 v21 s) ∧
      Kept s (selfAddressState base v26 v21 s) := by
  let t76 := advanceData s (sitePC base 76) .x17 12288
  let t77 := advanceData t76 (sitePC base 77) .x17 13408
  let t78 := advanceData t77 (sitePC base 78) .x5 (v26 + 13408)
  let t79 := advanceData t78 (sitePC base 79) .x6 (v21 <<< 3)
  let t80 := advanceData t79 (sitePC base 80) .x5 ((v26 + 13408) + (v21 <<< 3))
  have k76 : Kept s t76 := advance_kept (.refl s) _ _ _ rfl
  have k77 : Kept s t77 := advance_kept k76 _ _ _ rfl
  have k78 : Kept s t78 := advance_kept k77 _ _ _ rfl
  have k79 : Kept s t79 := advance_kept k78 _ _ _ rfl
  have k80 : Kept s t80 := advance_kept k79 _ _ _ rfl
  have r75 : BodyReplay base stop s [mark base 75] t76 := by
    have run := upper_register (region _ (.refl s) rfl) 75 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  have r76 : BodyReplay base stop t76 [mark base 76] t77 := by
    have h17 : t76.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k76 rfl) 76 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1120) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  have r77 : BodyReplay base stop t77 [mark base 77] t78 := by
    have h26 : t77.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t77.regs.get? .x17 = some 13408 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k77 rfl) 77 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) v26 13408 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  have r78 : BodyReplay base stop t78 [mark base 78] t79 := by
    have h21 : t78.regs.get? .x21 = some v21 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg21)))
    have run := shift_left_3 (region _ k78 rfl) 78 (read_put _ _ _)
      (.Regidx 21) (.Regidx 6) v21 rfl h21
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have r79 : BodyReplay base stop t79 [mark base 79] t80 := by
    have h5 : t79.regs.get? .x5 = some (v26 + 13408) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have h6 : t79.regs.get? .x6 = some (v21 <<< 3) :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k79 rfl) 79 (read_put _ _ _)
      (.Regidx 6) (.Regidx 5) (.Regidx 5) (v26 + 13408) (v21 <<< 3) rfl h5 h6
    rw [registerStep,fallPC,pc_add _ 79 80 _ rfl] at run
    exact run
  exact ⟨r75.append (r76.append (r77.append (r78.append (r79)))),k80⟩

def putSelfTrace (base v5 : Address) := [observe (sitePC base 80) (siteAt 80) (v5 + 0#64)]

def putSelfState (p : Placement) (base v5 : Address) (s : Machine) :=
  let t81 := storedWord p base 80 s (v5 + 0#64) 0
  t81

theorem putSelf_run {p : Placement} {s : Machine} {base stop v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 80)) (v5 + 0#64) (p.physical (v5 + 0#64)))
    (aligned : (v5 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (putSelfTrace base v5) (putSelfState p base v5 s) := by
  let t81 := storedWord p base 80 s (v5 + 0#64) 0
  have r80 : BodyReplay base stop s [observe (sitePC base 80) (siteAt 80) (v5 + 0#64)] t81 := by
    have addr : effectiveAddress s (siteAt 80) = (v5 + 0#64) := by
      change (s.regs.get? .x5).getD 0 + 0#64 = _
      rw [arg5]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 80 pc (.Regidx 0) (.Regidx 5) 0 v5 0 rfl arg5 rfl grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r80

def addedSelfTrace (base : Address) := [mark base 81,
  mark base 82]

def addedSelfState (base v21 : Address) (s : Machine) :=
  let t82 := advanceData s (sitePC base 82) .x21 (v21 + 1)
  let t83 := branchState t82 (sitePC base 64)
  t83

theorem addedSelf_run {p : Placement} {s : Machine} {base stop v21 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 81))
    (arg21 : s.regs.get? .x21 = some v21) :
    BodyReplay base stop s (addedSelfTrace base) (addedSelfState base v21 s) ∧
      Kept s (addedSelfState base v21 s) := by
  let t82 := advanceData s (sitePC base 82) .x21 (v21 + 1)
  let t83 := branchState t82 (sitePC base 64)
  have k82 : Kept s t82 := advance_kept (.refl s) _ _ _ rfl
  have k83 : Kept s t83 := kept_put (kept_put k82 .nextPC _ rfl) .PC _ rfl
  have r81 : BodyReplay base stop s [mark base 81] t82 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 81 pc
      (.Regidx 21) (.Regidx 21) (1) v21 rfl arg21
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  have r82 : BodyReplay base stop t82 [mark base 82] t83 := by
    have next := region _ (kept_put k82 .nextPC (fallPC base 82) rfl) rfl
    exact jumpAt (region _ k82 rfl) 82 64 (read_put _ _ _) (-58) rfl rfl next.compressed
  exact ⟨r81.append (r82),k83⟩

end Discv5.OnFindNode.RISCV64
