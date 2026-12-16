import Proofs.Discv5OnPingRISCV64Read

namespace Discv5.OnPing.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def addressSize (family : Address) : Address := if family = 4#64 then 4 else 16

def chooseAddress (base family : Address) (w : Machine) :=
  if family = 4#64 then branchState w (sitePC base 33)
  else advanceData (branchState w (sitePC base 32)) (sitePC base 33) .x12 16

def bytesCall (base endpoint family : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 28) .x11 (endpoint+16)
  let u := advanceData t (sitePC base 29) .x5 family
  let v := advanceData u (sitePC base 30) .x12 4
  let w := advanceData v (sitePC base 31) .x17 4
  called (chooseAddress base family w) (childPC base .bytes) (sitePC base 34)

def bytesEvents (base endpoint family : Address) : List Access :=
  [mark base 27,observe (sitePC base 28) (siteAt 28) (endpoint+8),mark base 29,mark base 30,mark base 31] ++
  (if family = 4#64 then [] else [mark base 32]) ++ [mark base 33]

theorem bytes_call {p : Placement} {s : Machine} {base stop endpoint family : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27)) (arg : s.regs.get? .x18 = some endpoint)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (endpoint+8))
    (word : mappedBytes (view p s) (endpoint+8) 8 = family)
    (aligned : Sail.BitVec.access (childPC base .bytes) 0 = 0#1) :
    BodyReplay base stop s (bytesEvents base endpoint family) (bytesCall base endpoint family s) ∧
    Kept s (bytesCall base endpoint family s) := by
  let t := advanceData s (sitePC base 28) .x11 (endpoint+16)
  let u := advanceData t (sitePC base 29) .x5 family
  let v := advanceData u (sitePC base 30) .x12 4
  let w := advanceData v (sitePC base 31) .x17 4
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r27 : BodyReplay base stop s [mark base 27] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 27 pc
      (.Regidx 18) (.Regidx 11) 16 endpoint rfl arg
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have source : t.regs.get? .x18 = some endpoint :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have r28 := read28 (region t kt rfl) (read_put _ _ _) source
    (grant _ (kept_put kt .nextPC _ rfl) rfl) word
  have r29 : BodyReplay base stop u [mark base 29] v := by
    have run := add_register_immediate (region u ku rfl) 29 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have r30 : BodyReplay base stop v [mark base 30] w := by
    have run := add_register_immediate (region v kv rfl) 30 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have left : w.regs.get? .x5 = some family := by
    unfold w v
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have right : w.regs.get? .x17 = some 4#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 31 + (6#13).signExtend 64 = sitePC base 33 := pc_add base 31 33 _ rfl
  have fall : fallPC base 31 = sitePC base 32 := pc_add base 31 32 _ rfl
  have next := region _ (kept_put kw .nextPC (fallPC base 31) rfl) rfl
  have r31 := branch_register (region w kw rfl) 31 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 6#13 .BEQ rfl family 4#64 left right (by rw [edge]; exact site_even next 33)
  dsimp only at r31
  rw [edge,fall] at r31
  have before := r27.append (r28.append (r29.append r30))
  have finish (y : Machine) (ky : Kept s y) (mem : y.mem = s.mem)
      (atPC : y.regs.get? .PC = some (sitePC base 33)) :
      BodyReplay base stop y [mark base 33] (called y (childPC base .bytes) (sitePC base 34)) ∧
      Kept s (called y (childPC base .bytes) (sitePC base 34)) :=
    ⟨call (region y ky mem) 33 34 atPC .bytes (-11542) rfl rfl rfl aligned
      (region _ (kept_put ky .nextPC _ rfl) mem).compressed,
     kept_put (kept_put (kept_put ky .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩
  unfold bytesCall bytesEvents chooseAddress
  by_cases h : family = 4#64
  · simp only [if_pos h]
    rw [if_pos (by simp [branchTaken,h])] at r31
    obtain ⟨jump,k⟩ := finish (branchState w (sitePC base 33))
      (kept_put (kept_put kw .nextPC _ rfl) .PC _ rfl) rfl (read_put _ _ _)
    exact ⟨before.append (r31.append jump),k⟩
  · simp only [if_neg h]
    rw [if_neg (by simp [branchTaken,h])] at r31
    let z := branchState w (sitePC base 32)
    let y := advanceData z (sitePC base 33) .x12 16
    have kz : Kept s z := kept_put (kept_put kw .nextPC _ rfl) .PC _ rfl
    have r32 : BodyReplay base stop z [mark base 32] y := by
      have run := add_register_immediate (region z kz rfl) 32 (read_put _ _ _)
        (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
      rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
      exact run
    obtain ⟨jump,k⟩ := finish y (advance_kept kz _ _ _ rfl) rfl (read_put _ _ _)
    exact ⟨before.append (r31.append (r32.append jump)),k⟩

end Discv5.OnPing.RISCV64
