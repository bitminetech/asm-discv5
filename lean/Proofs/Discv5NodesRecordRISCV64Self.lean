import Proofs.Discv5NodesRecordRISCV64Requested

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


def selfTarget (status : Address) : SiteIndex := if status = 0#64 then 96 else 133

def selfTrace (base : Address) := [mark base 95]

def selfStatus (base status : Address) (s : Machine) := branchState s (sitePC base (selfTarget status))

theorem self_branch {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 95)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (selfTrace base) (selfStatus base status s) ∧ Kept s (selfStatus base status s) ∧
    (selfStatus base status s).regs.get? .PC = some (sitePC base (selfTarget status)) := by
  have edge : sitePC base 95 + (120#13).signExtend 64 = sitePC base 133 := pc_add base 95 133 _ rfl
  have fall : fallPC base 95 = sitePC base 96 := pc_add base 95 96 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 95) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 95 pc next.compressed
    (.Regidx 10) (.Regidx 0) 120#13 .BNE rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 133)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold selfStatus selfTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path

def equalTrace (l : Layout) (base : Address) :=
  [observe (sitePC base 88) (siteAt 88) (l.workspace.base+8#64),
   mark base 89,
   mark base 90,
   mark base 91,
   mark base 92,
   mark base 93,mark base 94]

def sendEqual (l : Layout) (base : Address) (s : Machine) :=
  let t89 := advanceData s (sitePC base 89) .x5 l.state
  let t90 := advanceData t89 (sitePC base 90) .x10 (l.state+72#64)
  let t91 := advanceData t90 (sitePC base 91) .x17 4096#64
  let t92 := advanceData t91 (sitePC base 92) .x17 2264#64
  let t93 := advanceData t92 (sitePC base 93) .x11 l.output.base
  let t94 := advanceData t93 (sitePC base 94) .x12 32#64
  called t94 (childPC base .equal) (sitePC base 95)

theorem send_equal {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88))
    (work : s.regs.get? .x26 = some l.workspace.base)
    (grant : WordRead p (put s .nextPC (fallPC base 88)) (l.workspace.base+8#64))
    (data : mappedBytes (view p s) (l.workspace.base+8#64) 8 = l.state)
    (aligned : Sail.BitVec.access (childPC base .equal) 0 = 0#1) :
    BodyReplay base stop s (equalTrace l base) (sendEqual l base s) ∧
    Kept s (sendEqual l base s) := by
  let t89 := advanceData s (sitePC base 89) .x5 l.state
  let t90 := advanceData t89 (sitePC base 90) .x10 (l.state+72#64)
  let t91 := advanceData t90 (sitePC base 91) .x17 4096#64
  let t92 := advanceData t91 (sitePC base 92) .x17 2264#64
  let t93 := advanceData t92 (sitePC base 93) .x11 l.output.base
  let t94 := advanceData t93 (sitePC base 94) .x12 32#64
  have k89 : Kept s t89 := advance_kept (.refl s) _ _ _ rfl
  have k90 : Kept s t90 := advance_kept k89 _ _ _ rfl
  have k91 : Kept s t91 := advance_kept k90 _ _ _ rfl
  have k92 : Kept s t92 := advance_kept k91 _ _ _ rfl
  have k93 : Kept s t93 := advance_kept k92 _ _ _ rfl
  have k94 : Kept s t94 := advance_kept k93 _ _ _ rfl
  have r88 : BodyReplay base stop s [observe (sitePC base 88) (siteAt 88) (l.workspace.base+8#64)] t89 := by
    have run := load_dword (region _ (.refl s) rfl) 88 pc (.Regidx 26) (.Regidx 5) 8 l.workspace.base rfl work grant
    have load : mappedBytes (view p s) (l.workspace.base+(8 : BitVec 12).signExtend 64) 8 = l.state := data
    have addr : effectiveAddress s (siteAt 88) = l.workspace.base+8#64 := by
      change (s.regs.get? .x26).getD 0 + (8 : BitVec 12).signExtend 64 = _
      rw [work]; rfl
    dsimp only at run
    rw [observed,addr,load] at run
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  have r89 : BodyReplay base stop t89 [mark base 89] t90 := by
    have reg89_5 : t89.regs.get? .x5 = some l.state := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k89 rfl) 89 (read_put _ _ _)
      (.Regidx 5) (.Regidx 10) 72 l.state rfl reg89_5
    rw [registerStep,fallPC,pc_add _ 89 90 _ rfl] at run
    exact run
  have r90 : BodyReplay base stop t90 [mark base 90] t91 := by
    let z := put (put t90 .nextPC (fallPC base 90)) .x17 4096#64
    have eff : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 90).scalar).run
        (put t90 .nextPC (fallPC base 90)) = .ok (.Retire_Success ()) z := rfl
    have next : z.regs.get? .nextPC = some (fallPC base 90) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := retire_at (region _ k90 rfl) 90 (read_put _ _ _) eff next
    unfold z at run
    rw [fallPC,pc_add _ 90 91 _ rfl] at run
    exact run
  have r91 : BodyReplay base stop t91 [mark base 91] t92 := by
    have reg91_17 : t91.regs.get? .x17 = some 4096#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ k91 rfl) 91 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096#64 rfl reg91_17
    rw [registerStep,fallPC,pc_add _ 91 92 _ rfl] at run
    exact run
  have r92 : BodyReplay base stop t92 [mark base 92] t93 := by
    have reg92_26 : t92.regs.get? .x26 = some l.workspace.base := by
      unfold t92 t91 t90 t89
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have reg92_17 : t92.regs.get? .x17 = some 2264#64 := by
      exact advance_value _ _ _ _ (by decide)
    have run := add_registers (region _ k92 rfl) 92 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) l.workspace.base 2264#64 rfl reg92_26 reg92_17
    rw [registerStep,fallPC,pc_add _ 92 93 _ rfl] at run
    exact run
  have r93 : BodyReplay base stop t93 [mark base 93] t94 := by
    have run := add_register_immediate (region _ k93 rfl) 93 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 93 94 _ rfl] at run
    exact run
  have r94 : BodyReplay base stop t94 [mark base 94] (sendEqual l base s) :=
    call (region _ k94 rfl) 94 95 (read_put _ _ _) .equal (-13280) rfl rfl rfl aligned
      (region _ (kept_put k94 .nextPC _ rfl) rfl).compressed
  exact ⟨r88.append (r89.append (r90.append (r91.append (r92.append ((r93.append r94)))))),
    kept_put (kept_put (kept_put k94 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesRecord.RISCV64
