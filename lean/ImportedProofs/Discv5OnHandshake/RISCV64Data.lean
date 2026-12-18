import ImportedProofs.Discv5OnHandshake.RISCV64Compare

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base v26 : Address) := [observe (sitePC base 15) (siteAt 15) (v26 + 8#64)]

def readStateState (base word : Address) (s : Machine) :=
  let t16 := advanceData s (sitePC base 16) .x19 word
  t16

theorem readState_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 8#64))
    (data : mappedBytes (view p s) (v26 + 8#64) 8 = word) :
    BodyReplay base stop s (readStateTrace base v26) (readStateState base word s) ∧
      Kept s (readStateState base word s) := by
  let t16 := advanceData s (sitePC base 16) .x19 word
  have k16 : Kept s t16 := advance_kept (.refl s) _ _ _ rfl
  have r15 : BodyReplay base stop s [observe (sitePC base 15) (siteAt 15) (v26 + 8#64)] t16 := by
    have addr : effectiveAddress s (siteAt 15) = (v26 + 8#64) := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 15) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 15 pc (.Regidx 26) (.Regidx 19) 8 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 15 16 _ rfl] at path
    exact path
  exact ⟨r15,k16⟩

def readCountTrace (base v26 : Address) := [observe (sitePC base 24) (siteAt 24) (v26 + 352#64)]

def readCountState (base word : Address) (s : Machine) :=
  let t25 := advanceData s (sitePC base 25) .x5 word
  t25

theorem readCount_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 352#64))
    (data : mappedBytes (view p s) (v26 + 352#64) 8 = word) :
    BodyReplay base stop s (readCountTrace base v26) (readCountState base word s) ∧
      Kept s (readCountState base word s) := by
  let t25 := advanceData s (sitePC base 25) .x5 word
  have k25 : Kept s t25 := advance_kept (.refl s) _ _ _ rfl
  have r24 : BodyReplay base stop s [observe (sitePC base 24) (siteAt 24) (v26 + 352#64)] t25 := by
    have addr : effectiveAddress s (siteAt 24) = (v26 + 352#64) := by
      change (s.regs.get? .x26).getD 0 + 352#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 24) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 24 pc (.Regidx 26) (.Regidx 5) 352 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (352 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 24 25 _ rfl] at path
    exact path
  exact ⟨r24,k25⟩

def readVerdictTrace (base v5 : Address) := [observe (sitePC base 67) (siteAt 67) (v5 + 0#64)]

def readVerdictState (base word : Address) (s : Machine) :=
  let t68 := advanceData s (sitePC base 68) .x5 word
  t68

theorem readVerdict_run {p : Placement} {s : Machine} {base stop v5 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v5 + 0#64))
    (data : mappedBytes (view p s) (v5 + 0#64) 8 = word) :
    BodyReplay base stop s (readVerdictTrace base v5) (readVerdictState base word s) ∧
      Kept s (readVerdictState base word s) := by
  let t68 := advanceData s (sitePC base 68) .x5 word
  have k68 : Kept s t68 := advance_kept (.refl s) _ _ _ rfl
  have r67 : BodyReplay base stop s [observe (sitePC base 67) (siteAt 67) (v5 + 0#64)] t68 := by
    have addr : effectiveAddress s (siteAt 67) = (v5 + 0#64) := by
      change (s.regs.get? .x5).getD 0 + 0#64 = _
      rw [arg5]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 67) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 67 pc (.Regidx 5) (.Regidx 5) 0 v5 rfl arg5 input
    have loaded : mappedBytes (view p s) (v5 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 67 68 _ rfl] at path
    exact path
  exact ⟨r67,k68⟩

def sizeTrace (base v11 : Address) := [observe (sitePC base 31) (siteAt 31) (v11 + 0#64)]

def sizeState (p : Placement) (base v11 v5 : Address) (s : Machine) :=
  let t32 := storedWord p base 31 s (v11 + 0#64) v5
  t32

theorem size_run {p : Placement} {s : Machine} {base stop v11 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31))
    (arg11 : s.regs.get? .x11 = some v11)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 31)) (v11 + 0#64) (p.physical (v11 + 0#64)))
    (aligned : (v11 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (sizeTrace base v11) (sizeState p base v11 v5 s) := by
  let t32 := storedWord p base 31 s (v11 + 0#64) v5
  have r31 : BodyReplay base stop s [observe (sitePC base 31) (siteAt 31) (v11 + 0#64)] t32 := by
    have addr : effectiveAddress s (siteAt 31) = (v11 + 0#64) := by
      change (s.regs.get? .x11).getD 0 + 0#64 = _
      rw [arg11]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 31 pc (.Regidx 5) (.Regidx 11) 0 v11 v5 rfl arg11 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r31

def consumeTrace (base v9 : Address) := [observe (sitePC base 112) (siteAt 112) (v9 + 64#64)]

def consumeState (p : Placement) (base v9 : Address) (s : Machine) :=
  let t113 := storedWord p base 112 s (v9 + 64#64) 0
  t113

theorem consume_run {p : Placement} {s : Machine} {base stop v9 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 112))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 112)) (v9 + 64#64) (p.physical (v9 + 64#64)))
    (aligned : (v9 + 64#64).toNat % 8 = 0) :
    BodyReplay base stop s (consumeTrace base v9) (consumeState p base v9 s) := by
  let t113 := storedWord p base 112 s (v9 + 64#64) 0
  have r112 : BodyReplay base stop s [observe (sitePC base 112) (siteAt 112) (v9 + 64#64)] t113 := by
    have addr : effectiveAddress s (siteAt 112) = (v9 + 64#64) := by
      change (s.regs.get? .x9).getD 0 + 64#64 = _
      rw [arg9]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 112 pc (.Regidx 0) (.Regidx 9) 64 v9 0 rfl arg9 rfl grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r112

theorem join_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49)) :
    BodyReplay base stop s [mark base 49] (branchState s (sitePC base 55)) :=
  jumpAt (region _ (.refl s) rfl) 49 55 pc 18 rfl rfl
    (region _ (kept_put (.refl s) .nextPC _ rfl) rfl).compressed

end Discv5.OnHandshake.RISCV64
