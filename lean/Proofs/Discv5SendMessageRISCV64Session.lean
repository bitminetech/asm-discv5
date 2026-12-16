import Proofs.Discv5SendMessageRISCV64Buffers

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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

def sequenceTrace (base slot : Address) :=
  [observe (sitePC base 34) (siteAt 34) (slot+104),mark base 35,
   observe (sitePC base 36) (siteAt 36) (slot+104)]

def sequenceRaised (base n : Address) (s : Machine) :=
  advanceData (advanceData s (sitePC base 35) .x5 n) (sitePC base 36) .x5 (n+1#64)

def sequenceUpdate (p : Placement) (base slot n : Address) (s : Machine) :=
  storedWord p base 36 (sequenceRaised base n s) (slot+104) (n+1#64)

theorem sequence_run {p : Placement} {s : Machine} {base stop slot n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (lookup : s.regs.get? .x19 = some slot)
    (grant : WordRead p (put s .nextPC (fallPC base 34)) (slot+104))
    (data : mappedBytes (view p s) (slot+104) 8 = n)
    (write : OrdinaryWordWrite (put (sequenceRaised base n s) .nextPC (fallPC base 36))
      (slot+104) (p.physical (slot+104)))
    (aligned : (slot+104).toNat % 8 = 0) :
    BodyReplay base stop s (sequenceTrace base slot) (sequenceUpdate p base slot n s) ∧
    (sequenceUpdate p base slot n s).regs.get? .PC = some (sitePC base 37) := by
  let a := advanceData s (sitePC base 35) .x5 n
  let b := sequenceRaised base n s
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have addr : slot+(104 : BitVec 12).signExtend 64 = (slot+104) := rfl
  have target : slot+(104 : BitVec 12).signExtend 64 = (slot+104) := rfl
  have r34 : BodyReplay base stop s [observe (sitePC base 34) (siteAt 34) (slot+104)] a := by
    have run := load_dword (region _ (.refl s) rfl) 34 pc (.Regidx 19) (.Regidx 5) 104 slot rfl lookup grant
    have ea : effectiveAddress s (siteAt 34) = (slot+104) := by
      change (s.regs.get? .x19).getD 0 + (104 : BitVec 12).signExtend 64 = _
      rw [lookup]; rfl
    dsimp only at run
    rw [observed,ea,addr,data,registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have r35 : BodyReplay base stop a [mark base 35] b := by
    have reg : a.regs.get? .x5 = some n := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ ka rfl) 35 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) 1 n rfl reg
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have r36 : BodyReplay base stop b [observe (sitePC base 36) (siteAt 36) (slot+104)]
      (sequenceUpdate p base slot n s) := by
    have reg : b.regs.get? .x5 = some (n+1#64) := advance_value _ _ _ _ (by decide)
    have saved : b.regs.get? .x19 = some slot := by
      unfold b sequenceRaised
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact lookup
    have run := store_dword (region _ kb rfl) 36 (read_put _ _ _) (.Regidx 5) (.Regidx 19)
      104 slot (n+1#64) rfl saved reg write aligned
    have ea : effectiveAddress b (siteAt 36) = (slot+104) := by
      change (b.regs.get? .x19).getD 0 + (104 : BitVec 12).signExtend 64 = _
      rw [saved]; rfl
    dsimp only at run
    rw [observed,ea,target] at run
    exact run
  refine ⟨r34.append (r35.append r36),?_⟩
  change (put _ .PC (fallPC base 36)).regs.get? .PC = _
  rw [read_put,fallPC,pc_add _ 36 37 _ rfl]

def stampTrace (base slot work : Address) :=
  [observe (sitePC base 37) (siteAt 37) (work+24),mark base 38,
   observe (sitePC base 39) (siteAt 39) (slot+64)]

def stampRaised (base n : Address) (s : Machine) :=
  advanceData (advanceData s (sitePC base 38) .x6 n) (sitePC base 39) .x6 (n+1#64)

def stampUpdate (p : Placement) (base slot n : Address) (s : Machine) :=
  storedWord p base 39 (stampRaised base n s) (slot+64) (n+1#64)

theorem stamp_run {p : Placement} {s : Machine} {base stop slot work n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (lookup : s.regs.get? .x19 = some slot)
    (scratch : s.regs.get? .x26 = some work)
    (grant : WordRead p (put s .nextPC (fallPC base 37)) (work+24))
    (data : mappedBytes (view p s) (work+24) 8 = n)
    (write : OrdinaryWordWrite (put (stampRaised base n s) .nextPC (fallPC base 39))
      (slot+64) (p.physical (slot+64)))
    (aligned : (slot+64).toNat % 8 = 0) :
    BodyReplay base stop s (stampTrace base slot work) (stampUpdate p base slot n s) ∧
    (stampUpdate p base slot n s).regs.get? .PC = some (sitePC base 40) := by
  let a := advanceData s (sitePC base 38) .x6 n
  let b := stampRaised base n s
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have addr : work+(24 : BitVec 12).signExtend 64 = (work+24) := rfl
  have target : slot+(64 : BitVec 12).signExtend 64 = (slot+64) := rfl
  have r37 : BodyReplay base stop s [observe (sitePC base 37) (siteAt 37) (work+24)] a := by
    have run := load_dword (region _ (.refl s) rfl) 37 pc (.Regidx 26) (.Regidx 6) 24 work rfl scratch grant
    have ea : effectiveAddress s (siteAt 37) = (work+24) := by
      change (s.regs.get? .x26).getD 0 + (24 : BitVec 12).signExtend 64 = _
      rw [scratch]; rfl
    dsimp only at run
    rw [observed,ea,addr,data,registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have r38 : BodyReplay base stop a [mark base 38] b := by
    have reg : a.regs.get? .x6 = some n := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ ka rfl) 38 (read_put _ _ _)
      (.Regidx 6) (.Regidx 6) 1 n rfl reg
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have r39 : BodyReplay base stop b [observe (sitePC base 39) (siteAt 39) (slot+64)]
      (stampUpdate p base slot n s) := by
    have reg : b.regs.get? .x6 = some (n+1#64) := advance_value _ _ _ _ (by decide)
    have saved : b.regs.get? .x19 = some slot := by
      unfold b stampRaised
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact lookup
    have run := store_dword (region _ kb rfl) 39 (read_put _ _ _) (.Regidx 6) (.Regidx 19)
      64 slot (n+1#64) rfl saved reg write aligned
    have ea : effectiveAddress b (siteAt 39) = (slot+64) := by
      change (b.regs.get? .x19).getD 0 + (64 : BitVec 12).signExtend 64 = _
      rw [saved]; rfl
    dsimp only at run
    rw [observed,ea,target] at run
    exact run
  refine ⟨r37.append (r38.append r39),?_⟩
  change (put _ .PC (fallPC base 39)).regs.get? .PC = _
  rw [read_put,fallPC,pc_add _ 39 40 _ rfl]

end Discv5.SendMessage.RISCV64
