import Proofs.Discv5HandleMessageRISCV64Cells

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

def shortBodyJump (v : Address) := decide (v.toNat < 2)
def shortBodyTarget (v : Address) : SiteIndex := if shortBodyJump v then 95 else 21
def shortBodyTrace (base : Address) := [mark base 19, mark base 20]

def shortBodyState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 20) .x17 2) (sitePC base (shortBodyTarget v))

theorem shortBody_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 19)) (arg : s.regs.get? .x18 = some v) :
    BodyReplay base stop s (shortBodyTrace base) (shortBodyState base v s) ∧
      Kept s (shortBodyState base v s) := by
  let u := advanceData s (sitePC base 20) .x17 2
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 19] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 19 pc
      (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  have value : u.regs.get? .x18 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 2 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 20 + (238 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 20 95 _ rfl
  have fall : fallPC base 20 = sitePC base 21 := pc_add base 20 21 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 20) rfl) rfl
  have path := branch_register (region _ ku rfl) 20 (read_put _ _ _) next.compressed
    (.Regidx 18) (.Regidx 17) 238 .BLTU rfl v 2 value imm
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BLTU v 2 = shortBodyJump v := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt,shortBodyJump]
    omega
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold shortBodyState shortBodyTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : SiteIndex := if decodeFailedJump v then 95 else 46
def decodeFailedTrace (base : Address) := [mark base 45]

def decodeFailedState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (decodeFailedTrace base) (decodeFailedState base v s) ∧
      Kept s (decodeFailedState base v s) := by
  have edge : sitePC base 45 + (152 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 45 95 _ rfl
  have fall : fallPC base 45 = sitePC base 46 := pc_add base 45 46 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 45) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 45 pc next.compressed
    (.Regidx 10) (.Regidx 0) 152 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = decodeFailedJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold decodeFailedState decodeFailedTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def scalarRootJump (v : Address) := !(v == 2#64)
def scalarRootTarget (v : Address) : SiteIndex := if scalarRootJump v then 95 else 54
def scalarRootTrace (base : Address) := [mark base 52, mark base 53]

def scalarRootState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 53) .x17 2) (sitePC base (scalarRootTarget v))

theorem scalarRoot_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 52)) (arg : s.regs.get? .x6 = some v) :
    BodyReplay base stop s (scalarRootTrace base) (scalarRootState base v s) ∧
      Kept s (scalarRootState base v s) := by
  let u := advanceData s (sitePC base 53) .x17 2
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 52] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 52 pc
      (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have value : u.regs.get? .x6 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 2 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 53 + (128 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 53 95 _ rfl
  have fall : fallPC base 53 = sitePC base 54 := pc_add base 53 54 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 53) rfl) rfl
  have path := branch_register (region _ ku rfl) 53 (read_put _ _ _) next.compressed
    (.Regidx 6) (.Regidx 17) 128 .BNE rfl v 2 value imm
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BNE v 2 = scalarRootJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold scalarRootState scalarRootTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def missingIdJump (v : Address) := (v == 0#64)
def missingIdTarget (v : Address) : SiteIndex := if missingIdJump v then 95 else 58
def missingIdTrace (base : Address) := [mark base 57]

def missingIdState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (missingIdTarget v))

theorem missingId_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (missingIdTrace base) (missingIdState base v s) ∧
      Kept s (missingIdState base v s) := by
  have edge : sitePC base 57 + (116 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 57 95 _ rfl
  have fall : fallPC base 57 = sitePC base 58 := pc_add base 57 58 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 57) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 57 pc next.compressed
    (.Regidx 10) (.Regidx 0) 116 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = missingIdJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold missingIdState missingIdTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def nestedIdJump (v : Address) := !(v == 1#64)
def nestedIdTarget (v : Address) : SiteIndex := if nestedIdJump v then 95 else 62
def nestedIdTrace (base : Address) := [mark base 60, mark base 61]

def nestedIdState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 61) .x17 1) (sitePC base (nestedIdTarget v))

theorem nestedId_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (nestedIdTrace base) (nestedIdState base v s) ∧
      Kept s (nestedIdState base v s) := by
  let u := advanceData s (sitePC base 61) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 60] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 60 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have value : u.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 1 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 61 + (106 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 61 95 _ rfl
  have fall : fallPC base 61 = sitePC base 62 := pc_add base 61 62 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 61) rfl) rfl
  have path := branch_register (region _ ku rfl) 61 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 106 .BNE rfl v 1 value imm
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BNE v 1 = nestedIdJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold nestedIdState nestedIdTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def longIdJump (v : Address) := decide (8 < v.toNat)
def longIdTarget (v : Address) : SiteIndex := if longIdJump v then 95 else 65
def longIdTrace (base : Address) := [mark base 63, mark base 64]

def longIdState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 64) .x17 8) (sitePC base (longIdTarget v))

theorem longId_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 63)) (arg : s.regs.get? .x18 = some v) :
    BodyReplay base stop s (longIdTrace base) (longIdState base v s) ∧
      Kept s (longIdState base v s) := by
  let u := advanceData s (sitePC base 64) .x17 8
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 63] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 63 pc
      (.Regidx 0) (.Regidx 17) 8 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at run
    exact run
  have value : u.regs.get? .x18 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 8 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 64 + (96 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 64 95 _ rfl
  have fall : fallPC base 64 = sitePC base 65 := pc_add base 64 65 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 64) rfl) rfl
  have path := branch_register (region _ ku rfl) 64 (read_put _ _ _) next.compressed
    (.Regidx 17) (.Regidx 18) 96 .BLTU rfl 8 v imm value
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BLTU 8 v = longIdJump v := by
    apply Bool.eq_iff_iff.mpr
    simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt,longIdJump]
    omega
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold longIdState longIdTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def skipPingJump (v : Address) := !(v == 1#64)
def skipPingTarget (v : Address) : SiteIndex := if skipPingJump v then 80 else 78
def skipPingTrace (base : Address) := [mark base 76, mark base 77]

def skipPingState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 77) .x17 1) (sitePC base (skipPingTarget v))

theorem skipPing_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76)) (arg : s.regs.get? .x20 = some v) :
    BodyReplay base stop s (skipPingTrace base) (skipPingState base v s) ∧
      Kept s (skipPingState base v s) := by
  let u := advanceData s (sitePC base 77) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 76] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 76 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  have value : u.regs.get? .x20 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 1 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 77 + (10 : BitVec 13).signExtend 64 = sitePC base 80 :=
    pc_add base 77 80 _ rfl
  have fall : fallPC base 77 = sitePC base 78 := pc_add base 77 78 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 77) rfl) rfl
  have path := branch_register (region _ ku rfl) 77 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) 10 .BNE rfl v 1 value imm
    (by rw [edge]; exact site_even next 80)
  dsimp only at path
  have pick : branchTaken .BNE v 1 = skipPingJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold skipPingState skipPingTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def skipPongJump (v : Address) := !(v == 2#64)
def skipPongTarget (v : Address) : SiteIndex := if skipPongJump v then 84 else 82
def skipPongTrace (base : Address) := [mark base 80, mark base 81]

def skipPongState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 81) .x17 2) (sitePC base (skipPongTarget v))

theorem skipPong_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80)) (arg : s.regs.get? .x20 = some v) :
    BodyReplay base stop s (skipPongTrace base) (skipPongState base v s) ∧
      Kept s (skipPongState base v s) := by
  let u := advanceData s (sitePC base 81) .x17 2
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 80] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 80 pc
      (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have value : u.regs.get? .x20 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 2 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 81 + (10 : BitVec 13).signExtend 64 = sitePC base 84 :=
    pc_add base 81 84 _ rfl
  have fall : fallPC base 81 = sitePC base 82 := pc_add base 81 82 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 81) rfl) rfl
  have path := branch_register (region _ ku rfl) 81 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) 10 .BNE rfl v 2 value imm
    (by rw [edge]; exact site_even next 84)
  dsimp only at path
  have pick : branchTaken .BNE v 2 = skipPongJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold skipPongState skipPongTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def skipFindNodeJump (v : Address) := !(v == 3#64)
def skipFindNodeTarget (v : Address) : SiteIndex := if skipFindNodeJump v then 88 else 86
def skipFindNodeTrace (base : Address) := [mark base 84, mark base 85]

def skipFindNodeState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 85) .x17 3) (sitePC base (skipFindNodeTarget v))

theorem skipFindNode_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 84)) (arg : s.regs.get? .x20 = some v) :
    BodyReplay base stop s (skipFindNodeTrace base) (skipFindNodeState base v s) ∧
      Kept s (skipFindNodeState base v s) := by
  let u := advanceData s (sitePC base 85) .x17 3
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 84] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 84 pc
      (.Regidx 0) (.Regidx 17) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have value : u.regs.get? .x20 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 3 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 85 + (10 : BitVec 13).signExtend 64 = sitePC base 88 :=
    pc_add base 85 88 _ rfl
  have fall : fallPC base 85 = sitePC base 86 := pc_add base 85 86 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 85) rfl) rfl
  have path := branch_register (region _ ku rfl) 85 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) 10 .BNE rfl v 3 value imm
    (by rw [edge]; exact site_even next 88)
  dsimp only at path
  have pick : branchTaken .BNE v 3 = skipFindNodeJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold skipFindNodeState skipFindNodeTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def skipNodesJump (v : Address) := !(v == 4#64)
def skipNodesTarget (v : Address) : SiteIndex := if skipNodesJump v then 92 else 90
def skipNodesTrace (base : Address) := [mark base 88, mark base 89]

def skipNodesState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 89) .x17 4) (sitePC base (skipNodesTarget v))

theorem skipNodes_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88)) (arg : s.regs.get? .x20 = some v) :
    BodyReplay base stop s (skipNodesTrace base) (skipNodesState base v s) ∧
      Kept s (skipNodesState base v s) := by
  let u := advanceData s (sitePC base 89) .x17 4
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 88] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 88 pc
      (.Regidx 0) (.Regidx 17) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  have value : u.regs.get? .x20 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 4 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 89 + (10 : BitVec 13).signExtend 64 = sitePC base 92 :=
    pc_add base 89 92 _ rfl
  have fall : fallPC base 89 = sitePC base 90 := pc_add base 89 90 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 89) rfl) rfl
  have path := branch_register (region _ ku rfl) 89 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) 10 .BNE rfl v 4 value imm
    (by rw [edge]; exact site_even next 92)
  dsimp only at path
  have pick : branchTaken .BNE v 4 = skipNodesJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold skipNodesState skipNodesTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def skipTalkReqJump (v : Address) := !(v == 5#64)
def skipTalkReqTarget (v : Address) : SiteIndex := if skipTalkReqJump v then 95 else 94
def skipTalkReqTrace (base : Address) := [mark base 92, mark base 93]

def skipTalkReqState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 93) .x17 5) (sitePC base (skipTalkReqTarget v))

theorem skipTalkReq_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 92)) (arg : s.regs.get? .x20 = some v) :
    BodyReplay base stop s (skipTalkReqTrace base) (skipTalkReqState base v s) ∧
      Kept s (skipTalkReqState base v s) := by
  let u := advanceData s (sitePC base 93) .x17 5
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 92] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 92 pc
      (.Regidx 0) (.Regidx 17) 5 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 92 93 _ rfl] at run
    exact run
  have value : u.regs.get? .x20 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have imm : u.regs.get? .x17 = some 5 := advance_here _ _ _ _ (by decide)
  have edge : sitePC base 93 + (8 : BitVec 13).signExtend 64 = sitePC base 95 :=
    pc_add base 93 95 _ rfl
  have fall : fallPC base 93 = sitePC base 94 := pc_add base 93 94 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 93) rfl) rfl
  have path := branch_register (region _ ku rfl) 93 (read_put _ _ _) next.compressed
    (.Regidx 20) (.Regidx 17) 8 .BNE rfl v 5 value imm
    (by rw [edge]; exact site_even next 95)
  dsimp only at path
  have pick : branchTaken .BNE v 5 = skipTalkReqJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold skipTalkReqState skipTalkReqTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.HandleMessage.RISCV64
