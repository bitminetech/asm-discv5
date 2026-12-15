import Proofs.Discv5OnAddNodeRISCV64Steps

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

def guardTarget (len : Address) : SiteIndex := if 300 < len.toNat then 49 else 19

def mark (base : Address) (i : SiteIndex) := observe (sitePC base i) (siteAt i) 0

def guardTrace (base event : Address) : List Access :=
  [mark base 14,mark base 15,observe (sitePC base 16) (siteAt 16) (event+16#64),
    mark base 17,mark base 18]

def guardMoves (s : Machine) (base work event : Address) :=
  advanceData (advanceData s (sitePC base 15) .x26 work) (sitePC base 16) .x9 event

def guardCompare (s : Machine) (base len : Address) :=
  advanceData (advanceData s (sitePC base 17) .x18 len) (sitePC base 18) .x17 300#64

def guarded (s : Machine) (base work event len : Address) :=
  branchState (guardCompare (guardMoves s base work event) base len) (sitePC base (guardTarget len))

theorem advance_kept {s t : Machine} (h : Kept s t)
    (pc : Address) (r : Register) (v : RegisterType r) (allowed : volatile r = true) :
    Kept s (advanceData t pc r v) :=
  kept_put (kept_put (kept_put h .nextPC pc rfl) r v allowed) .PC pc rfl

theorem pc_add (base : Address) (i j : SiteIndex) (n : Address)
    (eq : BitVec.ofNat 64 (siteAt i).offset + n = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + n = sitePC base j := by
  rw [sitePC,sitePC,BitVec.add_assoc,eq]

theorem site_even {p : Placement} {s : Machine} {base stop : Address}
    (h : Ready p s base stop) (i : SiteIndex) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  obtain ⟨⟨even, fit⟩,_⟩ := image_site (site_mem i)
  change (siteAt i).offset + _ ≤ 170 at fit
  have bound : base.toNat + 172 ≤ 2^64 := h.valid
  have align := h.alignment
  rw [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

theorem guard_run {p : Placement} {s : Machine} {base stop work event len : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (event+16#64))
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (a0 : s.regs.get? .x10 = some work) (a1 : s.regs.get? .x11 = some event)
    (count : mappedBytes (view p s) (event+16#64) 8 = len) :
    BodyReplay base stop s (guardTrace base event) (guarded s base work event len) ∧
    Kept s (guarded s base work event len) ∧
    (guarded s base work event len).regs.get? .PC = some (sitePC base (guardTarget len)) := by
  let a := advanceData s (sitePC base 15) .x26 work
  let b := advanceData a (sitePC base 16) .x9 event
  let c := advanceData b (sitePC base 17) .x18 len
  let d := advanceData c (sitePC base 18) .x17 300#64
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] a := by
    have run := move_register (region s (.refl s) rfl) 14 pc (.Regidx 10) (.Regidx 26) work rfl a0
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have r15 : BodyReplay base stop a [mark base 15] b := by
    have arg : a.regs.get? .x11 = some event := by
      unfold a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a1
    have run := move_register (region a ka rfl) 15 (read_put _ _ _) (.Regidx 11) (.Regidx 9) event rfl arg
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have r16 : BodyReplay base stop b [observe (sitePC base 16) (siteAt 16) (event+16#64)] c := by
    have arg : b.regs.get? .x9 = some event :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have ram := read _ (kept_put kb .nextPC (fallPC base 16) rfl) rfl
    have run := load_dword (region b kb rfl) 16 (read_put _ _ _) (.Regidx 9) (.Regidx 18) 16 event rfl arg ram
    have load : mappedBytes (view p b) (event+(16 : BitVec 12).signExtend 64) 8 = len := count
    have addr : effectiveAddress b (siteAt 16) = event+16#64 := by
      change (b.regs.get? .x9).getD 0 + (16 : BitVec 12).signExtend 64 = _
      rw [arg]; rfl
    dsimp only at run
    rw [observed,addr,load,registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop c [mark base 17] d := by
    have run := add_register_immediate (region c kc rfl) 17 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 300 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have r18 : BodyReplay base stop d [mark base 18] (guarded s base work event len) := by
    have left : d.regs.get? .x17 = some 300#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : d.regs.get? .x18 = some len := by
      unfold d c advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put]
    have edge : sitePC base 18 + (100 : BitVec 13).signExtend 64 = sitePC base 49 :=
      pc_add base 18 49 _ rfl
    have fall : fallPC base 18 = sitePC base 19 := pc_add base 18 19 _ rfl
    have next := region _ (kept_put kd .nextPC (fallPC base 18) rfl) rfl
    have run := branch_register (region d kd rfl) 18 (read_put _ _ _) next.compressed
      (.Regidx 17) (.Regidx 18) 100 .BLTU rfl 300#64 len left right
      (by rw [edge]; exact site_even next 49)
    have test : branchTaken .BLTU 300#64 len = decide (300 < len.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken,zopz0zI_u,Sail.BitVec.toNatInt]
      omega
    dsimp only at run
    rw [test,edge,fall] at run
    unfold guarded guardTarget
    by_cases high : 300 < len.toNat
    · rw [if_pos high]
      rw [if_pos (decide_eq_true high)] at run
      exact run
    · rw [if_neg high]
      rw [if_neg (by simp [high])] at run
      exact run
  exact ⟨r14.append (r15.append (r16.append (r17.append r18))),
    kept_put (kept_put kd .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.OnAddNode.RISCV64
