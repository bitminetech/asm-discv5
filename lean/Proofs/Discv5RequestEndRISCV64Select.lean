import Proofs.Discv5RequestEndRISCV64Scale

namespace Discv5.RequestEnd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def replyCode (ok : Address) : Address := if ok == 0#64 then 3 else 2

def selectGateTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 64 else 63
def selectGateTrace (base : Address) := [mark base 62]
def selectGateState (base answer : Address) (s : Machine) := branchState s (sitePC base (selectGateTarget answer))

theorem selectGate_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (arg : s.regs.get? .x18 = some answer) :
    BodyReplay base stop s (selectGateTrace base) (selectGateState base answer s) ∧ Kept s (selectGateState base answer s) := by
  have edge : sitePC base 62 + (6 : BitVec 13).signExtend 64 = sitePC base 64 :=
    pc_add base 62 64 _ rfl
  have fall : fallPC base 62 = sitePC base 63 := pc_add base 62 63 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 62) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 62 pc next.compressed
    (.Regidx 18) (.Regidx 0) 6 .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 64)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold selectGateState selectGateTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def selecting (base ok : Address) (s : Machine) :=
  selectGateState base ok (advanceData s (sitePC base 62) .x5 3)

def selected (base ok : Address) (s : Machine) :=
  let t := selecting base ok s
  if ok == 0#64 then t else advanceData t (sitePC base 64) .x5 2

def selectTrace (base ok : Address) :=
  [mark base 61,mark base 62] ++ if ok == 0#64 then [] else [mark base 63]

theorem select_run {p : Placement} {s : Machine} {base stop ok : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 61)) (arg : s.regs.get? .x18 = some ok) :
    BodyReplay base stop s (selectTrace base ok) (selected base ok s) ∧ Kept s (selected base ok s) := by
  let t := advanceData s (sitePC base 62) .x5 3
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 61] t := by
    have path := add_register_immediate (region _ (.refl s) rfl) 61 pc
      (.Regidx 0) (.Regidx 5) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 61 62 _ rfl] at path
    exact path
  have reg : t.regs.get? .x18 = some ok :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  obtain ⟨gate,kg⟩ := selectGate_run (s := t) (fun u h m => region u (kt.trans h) m)
    (read_put _ _ _) reg
  unfold selectTrace selected
  split
  · exact ⟨first.append gate,kt.trans kg⟩
  · rename_i h
    have at63 : (selecting base ok s).regs.get? .PC = some (sitePC base 63) := by
      unfold selecting selectGateState selectGateTarget
      rw [if_neg h]
      exact read_put _ _ _
    have path := add_register_immediate (region _ (kt.trans kg) rfl) 63 at63
      (.Regidx 0) (.Regidx 5) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at path
    exact ⟨first.append (gate.append path),advance_kept (kt.trans kg) _ _ _ rfl⟩

end Discv5.RequestEnd.RISCV64
