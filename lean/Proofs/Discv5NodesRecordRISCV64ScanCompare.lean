import Proofs.Discv5NodesRecordRISCV64ScanGuard

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


open Discv5.Bucket.RISCV64 (put_replace)

def matchSite (word needle : Address) : SiteIndex := if word = needle then 88 else 86

def matchTrace (base ptr : Address) :=
  [observe (sitePC base 83) (siteAt 83) ptr,mark base 84,mark base 85]

def compared (s : Machine) (base ptr word needle : Address) :=
  let a := advanceData s (sitePC base 84) .x28 word
  let b := advanceData a (sitePC base 85) .x7 (ptr+2#64)
  branchState b (sitePC base (matchSite word needle))

theorem compare_run {p : Placement} {s : Machine} {base stop ptr word needle : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 83)) (pointer : s.regs.get? .x7 = some ptr)
    (arg : s.regs.get? .x10 = some needle)
    (grant : HalfRead p (put s .nextPC (fallPC base 83)) ptr)
    (data : half (view p s).byteAt ptr = word) :
    BodyReplay base stop s (matchTrace base ptr) (compared s base ptr word needle) ∧
    Kept s (compared s base ptr word needle) ∧
    (compared s base ptr word needle).regs.get? .PC = some (sitePC base (matchSite word needle)) := by
  let a := advanceData s (sitePC base 84) .x28 word
  let b := advanceData a (sitePC base 85) .x7 (ptr+2#64)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have r83 : BodyReplay base stop s [observe (sitePC base 83) (siteAt 83) ptr] a := by
    have zero : ptr + (0 : BitVec 12).signExtend 64 = ptr := BitVec.add_zero _
    have run := load_half (region s (.refl s) rfl) 83 pc (.Regidx 7) (.Regidx 28) 0 ptr rfl pointer
      (by rw [zero]; exact grant)
    have addr : effectiveAddress s (siteAt 83) = ptr := by
      change (s.regs.get? .x7).getD 0 + (0 : BitVec 12).signExtend 64 = _
      rw [pointer]; exact zero
    have value : (mappedBytes (view p s) ptr 2).zeroExtend 64 = word := data
    dsimp only at run
    rw [observed,addr,zero,value,registerStep,fallPC,pc_add _ 83 84 _ rfl] at run
    exact run
  have r84 : BodyReplay base stop a [mark base 84] b := by
    have rq : a.regs.get? .x7 = some ptr :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans pointer
    have run := add_register_immediate (region a ka rfl) 84 (read_put _ _ _)
      (.Regidx 7) (.Regidx 7) 2 ptr rfl rq
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have r85 : BodyReplay base stop b [mark base 85] (compared s base ptr word needle) := by
    have left : b.regs.get? .x28 = some word := by
      unfold b
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact advance_value _ _ _ _ (by decide)
    have right : b.regs.get? .x10 = some needle := by
      unfold b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact arg
    have edge : sitePC base 85 + (8 : BitVec 13).signExtend 64 = sitePC base 88 :=
      pc_add base 85 88 _ rfl
    have fall : fallPC base 85 = sitePC base 86 := pc_add base 85 86 _ rfl
    have next := region _ (kept_put kb .nextPC (fallPC base 85) rfl) rfl
    have run := branch_register (region b kb rfl) 85 (read_put _ _ _) next.compressed
      (.Regidx 28) (.Regidx 10) 8 .BEQ rfl word needle left right
      (by rw [edge]; exact site_even next 88)
    dsimp only at run
    rw [edge,fall] at run
    unfold compared matchSite
    by_cases hit : word = needle
    · rw [if_pos hit]
      rw [if_pos (by simp [branchTaken,hit])] at run
      exact run
    · rw [if_neg hit]
      rw [if_neg (by simp [branchTaken,hit])] at run
      exact run
  exact ⟨r83.append (r84.append r85),kept_put (kept_put kb .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

theorem jump_register_zero {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base i)) =
      .ok true (put s .nextPC (fallPC base i)))
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (branchState s (sitePC base i + imm.signExtend 64)) := by
  let ready := put s .nextPC (fallPC base i)
  let target := sitePC base i + imm.signExtend 64
  have pc : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have next : ready.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  have grant := permit_jump ready target aligned zca
  change (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready = _ at grant
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) (fallPC base i)).run m = .ok () m := rfl
  have changePC : put ready .nextPC target = put s .nextPC target :=
    put_replace s .nextPC (fallPC base i) target
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [op]
    change (execute_JAL imm (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc, run_read ready .nextPC _ next,
      grant, zeroWrite, changePC]
  exact retire_at entry i atPC effect (read_put _ _ _)

def retryTrace (base : Address) := [mark base 86,mark base 87]

def retryState (s : Machine) (base count : Address) :=
  branchState (advanceData s (sitePC base 87) .x6 (count-1#64)) (sitePC base 82)

theorem retry_run {p : Placement} {s : Machine} {base stop count : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 86)) (remaining : s.regs.get? .x6 = some count) :
    BodyReplay base stop s (retryTrace base) (retryState s base count) ∧
    Kept s (retryState s base count) ∧
    (retryState s base count).regs.get? .PC = some (sitePC base 82) := by
  let a := advanceData s (sitePC base 87) .x6 (count-1#64)
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have r86 : BodyReplay base stop s [mark base 86] a := by
    have run := add_register_immediate (region s (.refl s) rfl) 86 pc
      (.Regidx 6) (.Regidx 6) (-1) count rfl remaining
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    unfold a
    rw [BitVec.sub_eq_add_neg]
    exact run
  have edge : sitePC base 87 + (-16 : BitVec 21).signExtend 64 = sitePC base 82 :=
    pc_add base 87 82 _ rfl
  have pre := region _ (kept_put ka .nextPC (fallPC base 87) rfl) rfl
  have r87 := jump_register_zero (region a ka rfl) 87 (read_put _ _ _) (-16) rfl pre.compressed
    (by rw [edge]; exact site_even pre 82)
  rw [edge] at r87
  exact ⟨r86.append r87,kept_put (kept_put ka .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
