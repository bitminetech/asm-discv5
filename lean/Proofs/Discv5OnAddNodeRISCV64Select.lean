import Proofs.Discv5OnAddNodeRISCV64Prelude

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


def statusTarget (status : Address) : SiteIndex := if status = 0#64 then 43 else 49

def selectTrace (base : Address) := [mark base 42]

def tested (base status : Address) (s : Machine) := branchState s (sitePC base (statusTarget status))

theorem select_run {p : Placement} {s : Machine} {base stop status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42)) (reg : s.regs.get? .x10 = some status) :
    BodyReplay base stop s (selectTrace base) (tested base status s) ∧ Kept s (tested base status s) ∧
    (tested base status s).regs.get? .PC = some (sitePC base (statusTarget status)) := by
  have edge : sitePC base 42 + (20#13).signExtend 64 = sitePC base 49 := pc_add base 42 49 _ rfl
  have fall : fallPC base 42 = sitePC base 43 := pc_add base 42 43 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 42) rfl) rfl
  have path := branch_register (region s (.refl s) rfl) 42 pc next.compressed
    (.Regidx 10) (.Regidx 0) 20#13 .BNE rfl status 0#64 reg rfl (by rw [edge]; exact site_even next 49)
  dsimp only at path
  rw [edge,fall] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩
  unfold tested statusTarget
  by_cases ok : status = 0#64
  · rw [if_pos ok]
    rw [if_neg (by simp [branchTaken,ok])] at path
    exact path
  · rw [if_neg ok]
    rw [if_pos (by simp [branchTaken,ok])] at path
    exact path

def nodeTrace (base : Address) := [mark base 43,mark base 44,mark base 45,mark base 46,mark base 47,mark base 48]

def sendNode (l : Layout) (base : Address) (s : Machine) :=
  let a := advanceData s (sitePC base 44) .x10 l.workspace.base
  let b := advanceData a (sitePC base 45) .x17 4096#64
  let c := advanceData b (sitePC base 46) .x17 2264#64
  let d := advanceData c (sitePC base 47) .x11 l.output.base
  let e := advanceData d (sitePC base 48) .x12 l.record.base
  called e (childPC base .addNode) (sitePC base 49)

theorem send_node {l : Layout} {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (work : s.regs.get? .x26 = some l.workspace.base) (record : s.regs.get? .x19 = some l.record.base)
    (aligned : Sail.BitVec.access (childPC base .addNode) 0 = 0#1) :
    BodyReplay base stop s (nodeTrace base) (sendNode l base s) ∧ Kept s (sendNode l base s) := by
  let a := advanceData s (sitePC base 44) .x10 l.workspace.base
  let b := advanceData a (sitePC base 45) .x17 4096#64
  let c := advanceData b (sitePC base 46) .x17 2264#64
  let d := advanceData c (sitePC base 47) .x11 l.output.base
  let e := advanceData d (sitePC base 48) .x12 l.record.base
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have ke : Kept s e := advance_kept kd _ _ _ rfl
  have r43 : BodyReplay base stop s [mark base 43] a := by
    have run := move_register (region s (.refl s) rfl) 43 pc (.Regidx 26) (.Regidx 10) l.workspace.base rfl work
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have r44 := load_upper (region a ka rfl) 44 45 (read_put _ _ _) 4096#64 (fun _ => rfl) rfl rfl
  have r45 : BodyReplay base stop b [mark base 45] c := by
    have x : b.regs.get? .x17 = some 4096#64 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region b kb rfl) 45 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096 rfl x
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have r46 : BodyReplay base stop c [mark base 46] d := by
    have x : c.regs.get? .x17 = some 2264#64 := advance_value _ _ _ _ (by decide)
    have wb : c.regs.get? .x26 = some l.workspace.base := by
      unfold c b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact work
    have run := add_registers (region c kc rfl) 46 (read_put _ _ _) (.Regidx 17) (.Regidx 26)
      (.Regidx 11) l.workspace.base 2264 rfl wb x
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop d [mark base 47] e := by
    have recPtr : d.regs.get? .x19 = some l.record.base := by
      unfold d c b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact record
    have run := move_register (region d kd rfl) 47 (read_put _ _ _) (.Regidx 19) (.Regidx 12) l.record.base rfl recPtr
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop e [mark base 48] (sendNode l base s) :=
    call (region e ke rfl) 48 49 (read_put _ _ _) .addNode (-7880) rfl rfl rfl aligned
      (region _ (kept_put ke .nextPC _ rfl) rfl).compressed
  exact ⟨r43.append (r44.append (r45.append (r46.append (r47.append r48)))),
    kept_put (kept_put (kept_put ke .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnAddNode.RISCV64
