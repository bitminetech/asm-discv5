import ImportedProofs.Discv5OnHandshake.RISCV64Cells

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

def missJump (v : Address) := (v == 0#64)
def missTarget (v : Address) : SiteIndex := if missJump v then 122 else 22
def missTrace (base : Address) := [mark base 21]

def missState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (missTarget v))

theorem miss_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (missTrace base) (missState base v s) ∧
      Kept s (missState base v s) := by
  have edge : sitePC base 21 + (334 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 21 122 _ rfl
  have fall : fallPC base 21 = sitePC base 22 := pc_add base 21 22 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 21) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 21 pc next.compressed
    (.Regidx 10) (.Regidx 0) 334 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = missJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold missState missTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def absentRecordJump (v : Address) := (v == 0#64)
def absentRecordTarget (v : Address) : SiteIndex := if absentRecordJump v then 50 else 26
def absentRecordTrace (base : Address) := [mark base 25]

def absentRecordState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (absentRecordTarget v))

theorem absentRecord_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (absentRecordTrace base) (absentRecordState base v s) ∧
      Kept s (absentRecordState base v s) := by
  have edge : sitePC base 25 + (82 : BitVec 13).signExtend 64 = sitePC base 50 :=
    pc_add base 25 50 _ rfl
  have fall : fallPC base 25 = sitePC base 26 := pc_add base 25 26 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 25) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 25 pc next.compressed
    (.Regidx 5) (.Regidx 0) 82 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 50)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = absentRecordJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold absentRecordState absentRecordTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : SiteIndex := if decodeFailedJump v then 122 else 38
def decodeFailedTrace (base : Address) := [mark base 37]

def decodeFailedState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (decodeFailedTrace base) (decodeFailedState base v s) ∧
      Kept s (decodeFailedState base v s) := by
  have edge : sitePC base 37 + (282 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 37 122 _ rfl
  have fall : fallPC base 37 = sitePC base 38 := pc_add base 37 38 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 37) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 37 pc next.compressed
    (.Regidx 10) (.Regidx 0) 282 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = decodeFailedJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold decodeFailedState decodeFailedTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def idMismatchJump (v : Address) := (v == 0#64)
def idMismatchTarget (v : Address) : SiteIndex := if idMismatchJump v then 122 else 45
def idMismatchTrace (base : Address) := [mark base 44]

def idMismatchState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (idMismatchTarget v))

theorem idMismatch_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (idMismatchTrace base) (idMismatchState base v s) ∧
      Kept s (idMismatchState base v s) := by
  have edge : sitePC base 44 + (258 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 44 122 _ rfl
  have fall : fallPC base 44 = sitePC base 45 := pc_add base 44 45 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 44) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 44 pc next.compressed
    (.Regidx 10) (.Regidx 0) 258 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = idMismatchJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold idMismatchState idMismatchTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def noPeerJump (v : Address) := (v == 0#64)
def noPeerTarget (v : Address) : SiteIndex := if noPeerJump v then 122 else 54
def noPeerTrace (base : Address) := [mark base 53]

def noPeerState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (noPeerTarget v))

theorem noPeer_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (noPeerTrace base) (noPeerState base v s) ∧
      Kept s (noPeerState base v s) := by
  have edge : sitePC base 53 + (232 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 53 122 _ rfl
  have fall : fallPC base 53 = sitePC base 54 := pc_add base 53 54 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 53) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 53 pc next.compressed
    (.Regidx 10) (.Regidx 0) 232 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = noPeerJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold noPeerState noPeerTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def badIdentityJump (v : Address) := !(v == 0#64)
def badIdentityTarget (v : Address) : SiteIndex := if badIdentityJump v then 122 else 64
def badIdentityTrace (base : Address) := [mark base 63]

def badIdentityState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (badIdentityTarget v))

theorem badIdentity_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 63)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (badIdentityTrace base) (badIdentityState base v s) ∧
      Kept s (badIdentityState base v s) := by
  have edge : sitePC base 63 + (196 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 63 122 _ rfl
  have fall : fallPC base 63 = sitePC base 64 := pc_add base 63 64 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 63) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 63 pc next.compressed
    (.Regidx 10) (.Regidx 0) 196 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = badIdentityJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold badIdentityState badIdentityTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def badSignatureJump (v : Address) := !(v == 1#64)
def badSignatureTarget (v : Address) : SiteIndex := if badSignatureJump v then 122 else 70
def badSignatureTrace (base : Address) := [mark base 69]

def badSignatureState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (badSignatureTarget v))

theorem badSignature_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69)) (arg : s.regs.get? .x5 = some v)
    (expected : s.regs.get? .x17 = some 1) :
    BodyReplay base stop s (badSignatureTrace base) (badSignatureState base v s) ∧
      Kept s (badSignatureState base v s) := by
  have edge : sitePC base 69 + (178 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 69 122 _ rfl
  have fall : fallPC base 69 = sitePC base 70 := pc_add base 69 70 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 69) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 69 pc next.compressed
    (.Regidx 5) (.Regidx 17) 178 .BNE rfl v 1 arg expected
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BNE v 1 = badSignatureJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold badSignatureState badSignatureTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def badKeyJump (v : Address) := !(v == 0#64)
def badKeyTarget (v : Address) : SiteIndex := if badKeyJump v then 122 else 90
def badKeyTrace (base : Address) := [mark base 89]

def badKeyState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (badKeyTarget v))

theorem badKey_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 89)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (badKeyTrace base) (badKeyState base v s) ∧
      Kept s (badKeyState base v s) := by
  have edge : sitePC base 89 + (108 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 89 122 _ rfl
  have fall : fallPC base 89 = sitePC base 90 := pc_add base 89 90 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 89) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 89 pc next.compressed
    (.Regidx 10) (.Regidx 0) 108 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = badKeyJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold badKeyState badKeyTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : SiteIndex := if badTagJump v then 122 else 102
def badTagTrace (base : Address) := [mark base 101]

def badTagState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (badTagTarget v))

theorem badTag_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 101)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (badTagTrace base) (badTagState base v s) ∧
      Kept s (badTagState base v s) := by
  have edge : sitePC base 101 + (68 : BitVec 13).signExtend 64 = sitePC base 122 :=
    pc_add base 101 122 _ rfl
  have fall : fallPC base 101 = sitePC base 102 := pc_add base 101 102 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 101) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 101 pc next.compressed
    (.Regidx 10) (.Regidx 0) 68 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 122)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = badTagJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold badTagState badTagTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def cachedJump (v : Address) := (v == 0#64)
def cachedTarget (v : Address) : SiteIndex := if cachedJump v then 120 else 114
def cachedTrace (base : Address) := [mark base 113]

def cachedState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (cachedTarget v))

theorem cached_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 113)) (arg : s.regs.get? .x21 = some v) :
    BodyReplay base stop s (cachedTrace base) (cachedState base v s) ∧
      Kept s (cachedState base v s) := by
  have edge : sitePC base 113 + (24 : BitVec 13).signExtend 64 = sitePC base 120 :=
    pc_add base 113 120 _ rfl
  have fall : fallPC base 113 = sitePC base 114 := pc_add base 113 114 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 113) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 113 pc next.compressed
    (.Regidx 21) (.Regidx 0) 24 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 120)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = cachedJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold cachedState cachedTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnHandshake.RISCV64
