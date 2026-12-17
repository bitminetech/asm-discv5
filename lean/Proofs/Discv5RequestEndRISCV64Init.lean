import Proofs.Discv5RequestEndRISCV64Calls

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

variable {s t : Machine} {base : Address}
variable {stop : Address} {u : Machine} {xs ys : List Access}

open Discv5.LogDistance.RISCV64 (Site)

private theorem same_instruction {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites)
    (eq : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have small {site : Site} (h : site ∈ sites) : site.offset < 2^64 := by
    have size := (image_site h).1.2
    change site.offset + site.encoding.width ≤ Image.riscv64.length at size
    have cap : Image.riscv64.length < 2^64 := by decide
    omega
  have off : a.offset = b.offset := by
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small ha),Nat.mod_eq_of_lt (small hb)] using h
  have distinct : (sites.map (·.offset)).Nodup := by decide +kernel
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp distinct)
  obtain ⟨i,hi,ai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,bj⟩ := List.mem_iff_getElem.mp hb
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · have ne := pair i j hi hj lt
    rw [ai,bj] at ne
    exact False.elim (ne off)
  · subst j
    exact ai.symm.trans bj
  · have ne := pair j i hj hi gt
    rw [ai,bj] at ne
    exact False.elim (ne off.symm)

theorem BodyReplay.segment_unique (left : BodyReplay base stop s xs t)
    (right : BodyReplay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next site ha pc _ _ _ retired _ ih =>
    cases right with
    | done => simp at size
    | next other hb pc' _ _ _ retired' tail =>
      have eq := same_instruction ha hb (Option.some.inj (pc.symm.trans pc'))
      subst other
      rw [retired] at retired'
      cases retired'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

variable {p : Placement} {s : Machine} {base stop : Address}

def setupCall (s : Machine) (base v10 v11 v12 : Address) :=
  let t := advanceData s (sitePC base 15) .x26 v10
  let u := advanceData t (sitePC base 16) .x9 v11
  let v := advanceData u (sitePC base 17) .x18 v12
  v

def setupEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16]

theorem setup_call {v10 v11 v12 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v11 : s.regs.get? .x11 = some v11)
    (arg_v12 : s.regs.get? .x12 = some v12)
    :
    BodyReplay base stop s (setupEvents base) (setupCall s base v10 v11 v12) ∧
      Kept s (setupCall s base v10 v11 v12) := by
  let t := advanceData s (sitePC base 15) .x26 v10
  let u := advanceData t (sitePC base 16) .x9 v11
  let v := advanceData u (sitePC base 17) .x18 v12
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x11 = some v11 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v11
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 15] u := by
    have run := move_register (region _ kt rfl) 15 (read_put _ _ _)
      (.Regidx 11) (.Regidx 9) v11 rfl h1
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x12 = some v12 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v12
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 16] v := by
    have run := move_register (region _ ku rfl) 16 (read_put _ _ _)
      (.Regidx 12) (.Regidx 18) v12 rfl h2
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  exact ⟨r0.append (r1.append (r2)),kv⟩

end Discv5.RequestEnd.RISCV64
