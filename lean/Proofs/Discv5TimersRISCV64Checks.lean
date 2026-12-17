import Proofs.Discv5TimersRISCV64ByteSteps
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def forPeerJump (v : Address) := !(v == 1#64)
def forPeerTarget (v : Address) : SiteIndex := if forPeerJump v then 53 else 45
def forPeerTrace (base : Address) : List Access := [mark base 43,mark base 44]

private theorem forPeerTest : ∀ v : Address, branchTaken .BNE v 1 = forPeerJump v := by
  intro v
  rfl

def forPeerState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 44) .x17 1) (sitePC base (forPeerTarget v))

theorem forPeer_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (forPeerTrace base) (forPeerState base v s) ∧ Kept s (forPeerState base v s) := by
  let u := advanceData s (sitePC base 44) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 43] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 43 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 44 + (34 : BitVec 13).signExtend 64 = sitePC base 53 :=
    pc_add base 44 53 _ rfl
  have fall : fallPC base 44 = sitePC base 45 := pc_add base 44 45 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 44) rfl) rfl
  have path := branch_register (region u ku rfl) 44 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 34 .BNE rfl v 1 left right
    (by rw [edge]; exact site_even next 53)
  dsimp only at path
  rw [edge,fall,forPeerTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold forPeerState forPeerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def vacantTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 30 else 23
def vacantTrace (base : Address) := [mark base 22]
def vacantState (base answer : Address) (s : Machine) := branchState s (sitePC base (vacantTarget answer))

theorem vacant_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg : s.regs.get? .x5 = some answer) :
    BodyReplay base stop s (vacantTrace base) (vacantState base answer s) ∧ Kept s (vacantState base answer s) := by
  have edge : sitePC base 22 + ((28) : BitVec 13).signExtend 64 = sitePC base 30 :=
    pc_add base 22 30 _ rfl
  have fall : fallPC base 22 = sitePC base 23 := pc_add base 22 23 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 22) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 22 pc next.compressed
    (.Regidx 5) (.Regidx 0) (28) .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 30)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold vacantState vacantTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def notExpiredNext (pos endAt : Address) : SiteIndex :=
  if decide (pos.toNat < endAt.toNat) then 30 else 25

def notExpiredState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (notExpiredNext pos endAt))

def notExpiredTrace (base : Address) := [mark base 24]

theorem notExpired_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24)) (count : s.regs.get? .x20 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (notExpiredTrace base) (notExpiredState base pos endAt s) ∧
      Kept s (notExpiredState base pos endAt s) := by
  have edge : sitePC base 24 + ((20) : BitVec 13).signExtend 64 = sitePC base 30 :=
    pc_add base 24 30 _ rfl
  have fall : fallPC base 24 = sitePC base 25 := pc_add base 24 25 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 24) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 24 pc next.compressed
    (.Regidx 20) (.Regidx 5) (20) .BLTU rfl pos endAt count bound (by rw [edge]; exact site_even next 30)
  dsimp only at path
  have pick : branchTaken .BLTU pos endAt = decide (pos.toNat < endAt.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold notExpiredState notExpiredNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def moreRequestsTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 21 else 33
def moreRequestsTrace (base : Address) := [mark base 32]
def moreRequestsState (base answer : Address) (s : Machine) := branchState s (sitePC base (moreRequestsTarget answer))

theorem moreRequests_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (arg : s.regs.get? .x19 = some answer) :
    BodyReplay base stop s (moreRequestsTrace base) (moreRequestsState base answer s) ∧ Kept s (moreRequestsState base answer s) := by
  have edge : sitePC base 32 + ((-38) : BitVec 13).signExtend 64 = sitePC base 21 :=
    pc_add base 32 21 _ rfl
  have fall : fallPC base 32 = sitePC base 33 := pc_add base 32 33 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 32) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 32 pc next.compressed
    (.Regidx 19) (.Regidx 0) (-38) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 21)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold moreRequestsState moreRequestsTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def checkLaterNext (pos endAt : Address) : SiteIndex :=
  if decide (pos.toNat < endAt.toNat) then 70 else 35

def checkLaterState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (checkLaterNext pos endAt))

def checkLaterTrace (base : Address) := [mark base 34]

theorem checkLater_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34)) (count : s.regs.get? .x20 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (checkLaterTrace base) (checkLaterState base pos endAt s) ∧
      Kept s (checkLaterState base pos endAt s) := by
  have edge : sitePC base 34 + ((118) : BitVec 13).signExtend 64 = sitePC base 70 :=
    pc_add base 34 70 _ rfl
  have fall : fallPC base 34 = sitePC base 35 := pc_add base 34 35 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 34) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 34 pc next.compressed
    (.Regidx 20) (.Regidx 5) (118) .BLTU rfl pos endAt count bound (by rw [edge]; exact site_even next 70)
  dsimp only at path
  have pick : branchTaken .BLTU pos endAt = decide (pos.toNat < endAt.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold checkLaterState checkLaterNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def isPendingTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 53 else 47
def isPendingTrace (base : Address) := [mark base 46]
def isPendingState (base answer : Address) (s : Machine) := branchState s (sitePC base (isPendingTarget answer))

theorem isPending_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (arg : s.regs.get? .x5 = some answer) :
    BodyReplay base stop s (isPendingTrace base) (isPendingState base answer s) ∧ Kept s (isPendingState base answer s) := by
  have edge : sitePC base 46 + ((26) : BitVec 13).signExtend 64 = sitePC base 53 :=
    pc_add base 46 53 _ rfl
  have fall : fallPC base 46 = sitePC base 47 := pc_add base 46 47 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 46) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 46 pc next.compressed
    (.Regidx 5) (.Regidx 0) (26) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 53)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold isPendingState isPendingTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def notDueNext (pos endAt : Address) : SiteIndex :=
  if decide (pos.toNat < endAt.toNat) then 53 else 49

def notDueState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (notDueNext pos endAt))

def notDueTrace (base : Address) := [mark base 48]

theorem notDue_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48)) (count : s.regs.get? .x20 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (notDueTrace base) (notDueState base pos endAt s) ∧
      Kept s (notDueState base pos endAt s) := by
  have edge : sitePC base 48 + ((18) : BitVec 13).signExtend 64 = sitePC base 53 :=
    pc_add base 48 53 _ rfl
  have fall : fallPC base 48 = sitePC base 49 := pc_add base 48 49 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 48) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 48 pc next.compressed
    (.Regidx 20) (.Regidx 5) (18) .BLTU rfl pos endAt count bound (by rw [edge]; exact site_even next 53)
  dsimp only at path
  have pick : branchTaken .BLTU pos endAt = decide (pos.toNat < endAt.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold notDueState notDueNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def firstChoiceTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 52 else 50
def firstChoiceTrace (base : Address) := [mark base 49]
def firstChoiceState (base answer : Address) (s : Machine) := branchState s (sitePC base (firstChoiceTarget answer))

theorem firstChoice_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49))
    (arg : s.regs.get? .x21 = some answer) :
    BodyReplay base stop s (firstChoiceTrace base) (firstChoiceState base answer s) ∧ Kept s (firstChoiceState base answer s) := by
  have edge : sitePC base 49 + ((12) : BitVec 13).signExtend 64 = sitePC base 52 :=
    pc_add base 49 52 _ rfl
  have fall : fallPC base 49 = sitePC base 50 := pc_add base 49 50 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 49) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 49 pc next.compressed
    (.Regidx 21) (.Regidx 0) (12) .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 52)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold firstChoiceState firstChoiceTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def noEarlierNext (pos endAt : Address) : SiteIndex :=
  if decide (endAt.toNat ≤ pos.toNat) then 53 else 52

def noEarlierState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (noEarlierNext pos endAt))

def noEarlierTrace (base : Address) := [mark base 51]

theorem noEarlier_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51)) (count : s.regs.get? .x5 = some pos) (bound : s.regs.get? .x6 = some endAt) :
    BodyReplay base stop s (noEarlierTrace base) (noEarlierState base pos endAt s) ∧
      Kept s (noEarlierState base pos endAt s) := by
  have edge : sitePC base 51 + ((6) : BitVec 13).signExtend 64 = sitePC base 53 :=
    pc_add base 51 53 _ rfl
  have fall : fallPC base 51 = sitePC base 52 := pc_add base 51 52 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 51) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 51 pc next.compressed
    (.Regidx 5) (.Regidx 6) (6) .BGEU rfl pos endAt count bound (by rw [edge]; exact site_even next 53)
  dsimp only at path
  have pick : branchTaken .BGEU pos endAt = decide (endAt.toNat ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold noEarlierState noEarlierNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def morePeersTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 42 else 56
def morePeersTrace (base : Address) := [mark base 55]
def morePeersState (base answer : Address) (s : Machine) := branchState s (sitePC base (morePeersTarget answer))

theorem morePeers_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg : s.regs.get? .x19 = some answer) :
    BodyReplay base stop s (morePeersTrace base) (morePeersState base answer s) ∧ Kept s (morePeersState base answer s) := by
  have edge : sitePC base 55 + ((-46) : BitVec 13).signExtend 64 = sitePC base 42 :=
    pc_add base 55 42 _ rfl
  have fall : fallPC base 55 = sitePC base 56 := pc_add base 55 56 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 55) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 55 pc next.compressed
    (.Regidx 19) (.Regidx 0) (-46) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 42)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold morePeersState morePeersTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def noPeerTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 70 else 57
def noPeerTrace (base : Address) := [mark base 56]
def noPeerState (base answer : Address) (s : Machine) := branchState s (sitePC base (noPeerTarget answer))

theorem noPeer_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56))
    (arg : s.regs.get? .x21 = some answer) :
    BodyReplay base stop s (noPeerTrace base) (noPeerState base answer s) ∧ Kept s (noPeerState base answer s) := by
  have edge : sitePC base 56 + ((40) : BitVec 13).signExtend 64 = sitePC base 70 :=
    pc_add base 56 70 _ rfl
  have fall : fallPC base 56 = sitePC base 57 := pc_add base 56 57 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 56) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 56 pc next.compressed
    (.Regidx 21) (.Regidx 0) (40) .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 70)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold noPeerState noPeerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def disabledTarget (answer : Address) : SiteIndex := if (answer == 0#64) then 80 else 72
def disabledTrace (base : Address) := [mark base 71]
def disabledState (base answer : Address) (s : Machine) := branchState s (sitePC base (disabledTarget answer))

theorem disabled_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 71))
    (arg : s.regs.get? .x5 = some answer) :
    BodyReplay base stop s (disabledTrace base) (disabledState base answer s) ∧ Kept s (disabledState base answer s) := by
  have edge : sitePC base 71 + ((32) : BitVec 13).signExtend 64 = sitePC base 80 :=
    pc_add base 71 80 _ rfl
  have fall : fallPC base 71 = sitePC base 72 := pc_add base 71 72 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 71) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 71 pc next.compressed
    (.Regidx 5) (.Regidx 0) (32) .BEQ rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 80)
  dsimp only at path
  have pick : branchTaken .BEQ answer 0#64 = (answer == 0#64) := by
    simp [branchTaken]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold disabledState disabledTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def waitingNext (pos endAt : Address) : SiteIndex :=
  if decide (pos.toNat < endAt.toNat) then 80 else 73

def waitingState (base pos endAt : Address) (s : Machine) :=
  branchState s (sitePC base (waitingNext pos endAt))

def waitingTrace (base : Address) := [mark base 72]

theorem waiting_run {p : Placement} {s : Machine} {base stop pos endAt : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 72)) (count : s.regs.get? .x20 = some pos) (bound : s.regs.get? .x5 = some endAt) :
    BodyReplay base stop s (waitingTrace base) (waitingState base pos endAt s) ∧
      Kept s (waitingState base pos endAt s) := by
  have edge : sitePC base 72 + ((28) : BitVec 13).signExtend 64 = sitePC base 80 :=
    pc_add base 72 80 _ rfl
  have fall : fallPC base 72 = sitePC base 73 := pc_add base 72 73 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 72) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 72 pc next.compressed
    (.Regidx 20) (.Regidx 5) (28) .BLTU rfl pos endAt count bound (by rw [edge]; exact site_even next 80)
  dsimp only at path
  have pick : branchTaken .BLTU pos endAt = decide (pos.toNat < endAt.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold waitingState waitingNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def moreLookupsTarget (answer : Address) : SiteIndex := if (!(answer == 0#64)) then 84 else 90
def moreLookupsTrace (base : Address) := [mark base 89]
def moreLookupsState (base answer : Address) (s : Machine) := branchState s (sitePC base (moreLookupsTarget answer))

theorem moreLookups_run {p : Placement} {s : Machine} {base stop answer : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 89))
    (arg : s.regs.get? .x19 = some answer) :
    BodyReplay base stop s (moreLookupsTrace base) (moreLookupsState base answer s) ∧ Kept s (moreLookupsState base answer s) := by
  have edge : sitePC base 89 + ((-14) : BitVec 13).signExtend 64 = sitePC base 84 :=
    pc_add base 89 84 _ rfl
  have fall : fallPC base 89 = sitePC base 90 := pc_add base 89 90 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 89) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 89 pc next.compressed
    (.Regidx 19) (.Regidx 0) (-14) .BNE rfl answer 0#64 arg rfl
    (by rw [edge]; exact site_even next 84)
  dsimp only at path
  have pick : branchTaken .BNE answer 0#64 = (!(answer == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold moreLookupsState moreLookupsTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.Timers.RISCV64
