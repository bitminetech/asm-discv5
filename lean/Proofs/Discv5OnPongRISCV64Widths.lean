import Proofs.Discv5OnPongRISCV64Pieces
namespace Discv5.OnPong.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def ipv4Jump (v : Address) := (v == 4#64)
def ipv4Target (v : Address) : SiteIndex := if ipv4Jump v then 48 else 46
def ipv4Trace (base : Address) : List Access := [mark base 44,mark base 45]

private theorem ipv4Test : ∀ v : Address, branchTaken .BEQ v 4 = ipv4Jump v := by
  intro v
  rfl

def ipv4State (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 45) .x17 4) (sitePC base (ipv4Target v))

theorem ipv4_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44)) (arg : s.regs.get? .x22 = some v) :
    BodyReplay base stop s (ipv4Trace base) (ipv4State base v s) ∧ Kept s (ipv4State base v s) := by
  let u := advanceData s (sitePC base 45) .x17 4
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 44] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 44 pc
      (.Regidx 0) (.Regidx 17) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have left : u.regs.get? .x22 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 4 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 45 + (10 : BitVec 13).signExtend 64 = sitePC base 48 :=
    pc_add base 45 48 _ rfl
  have fall : fallPC base 45 = sitePC base 46 := pc_add base 45 46 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 45) rfl) rfl
  have path := branch_register (region u ku rfl) 45 (read_put _ _ _) next.compressed
    (.Regidx 22) (.Regidx 17) 10 .BEQ rfl v 4 left right
    (by rw [edge]; exact site_even next 48)
  dsimp only at path
  rw [edge,fall,ipv4Test] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold ipv4State ipv4Target
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path


def ipv6Jump (v : Address) := !(v == 16#64)
def ipv6Target (v : Address) : SiteIndex := if ipv6Jump v then 82 else 48
def ipv6Trace (base : Address) : List Access := [mark base 46,mark base 47]

private theorem ipv6Test : ∀ v : Address, branchTaken .BNE v 16 = ipv6Jump v := by
  intro v
  rfl

def ipv6State (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 47) .x17 16) (sitePC base (ipv6Target v))

theorem ipv6_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46)) (arg : s.regs.get? .x22 = some v) :
    BodyReplay base stop s (ipv6Trace base) (ipv6State base v s) ∧ Kept s (ipv6State base v s) := by
  let u := advanceData s (sitePC base 47) .x17 16
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 46] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 46 pc
      (.Regidx 0) (.Regidx 17) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have left : u.regs.get? .x22 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 16 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 47 + (104 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 47 82 _ rfl
  have fall : fallPC base 47 = sitePC base 48 := pc_add base 47 48 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 47) rfl) rfl
  have path := branch_register (region u ku rfl) 47 (read_put _ _ _) next.compressed
    (.Regidx 22) (.Regidx 17) 104 .BNE rfl v 16 left right
    (by rw [edge]; exact site_even next 82)
  dsimp only at path
  rw [edge,fall,ipv6Test] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold ipv6State ipv6Target
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path


def badPortNext (pos : Address) : SiteIndex :=
  if decide (65536 ≤ pos.toNat) then 82 else 58

def badPortState (base pos : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 57) .x17 65536) (sitePC base (badPortNext pos))

def badPortTrace (base : Address) := [mark base 56,mark base 57]

theorem badPort_run {p : Placement} {s : Machine} {base stop pos : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 56)) (count : s.regs.get? .x23 = some pos) :
    BodyReplay base stop s (badPortTrace base) (badPortState base pos s) ∧
      Kept s (badPortState base pos s) := by
  let t := advanceData s (sitePC base 57) .x17 65536
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 56] t := by
    have run := upper_register (region _ (.refl s) rfl) 56 pc 16 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 56 57 _ rfl] at run
    exact run
  have idx : t.regs.get? .x23 = some pos :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count
  have h : t.regs.get? .x17 = some 65536#64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 57 + (78 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 57 82 _ rfl
  have fall : fallPC base 57 = sitePC base 58 := pc_add base 57 58 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 57) rfl) rfl
  have path := branch_register (region t kt rfl) 57 (read_put _ _ _) next.compressed
    (.Regidx 23) (.Regidx 17) 78 .BGEU rfl pos 65536#64 idx h (by rw [edge]; exact site_even next 82)
  dsimp only at path
  have pick : branchTaken .BGEU pos 65536#64 = decide (65536 ≤ pos.toNat) := by
    simp [branchTaken,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  rw [edge,fall,pick] at path
  refine ⟨a.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold badPortState badPortNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnPong.RISCV64
