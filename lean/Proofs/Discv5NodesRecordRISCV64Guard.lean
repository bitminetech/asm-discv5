import Proofs.Discv5NodesRecordRISCV64Steps

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def guardTarget (kind : Address) : SiteIndex := if kind ≠ 2#64 then 133 else 21

def mark (base : Address) (i : SiteIndex) := observe (sitePC base i) (siteAt i) 0

def guardTrace (base item : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16,mark base 17,observe (sitePC base 18) (siteAt 18) item,
    mark base 19,mark base 20]

def guardMoves (s : Machine) (base work item request lookup : Address) :=
  let a := advanceData s (sitePC base 15) .x26 work
  let b := advanceData a (sitePC base 16) .x9 item
  let c := advanceData b (sitePC base 17) .x18 request
  advanceData c (sitePC base 18) .x19 lookup

def guardCompare (s : Machine) (base kind : Address) :=
  advanceData (advanceData s (sitePC base 19) .x5 kind) (sitePC base 20) .x17 2#64

def guarded (s : Machine) (base work item request lookup kind : Address) :=
  branchState (guardCompare (guardMoves s base work item request lookup) base kind)
    (sitePC base (guardTarget kind))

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
  change (siteAt i).offset + _ ≤ 442 at fit
  have bound : base.toNat + 444 ≤ 2^64 := h.valid
  have align := h.alignment
  rw [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

theorem guard_run {p : Placement} {s : Machine} {base stop work item request lookup kind : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t item)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (a0 : s.regs.get? .x10 = some work) (a1 : s.regs.get? .x11 = some item)
    (a2 : s.regs.get? .x12 = some request) (a3 : s.regs.get? .x13 = some lookup)
    (tag : mappedBytes (view p s) item 8 = kind) :
    BodyReplay base stop s (guardTrace base item) (guarded s base work item request lookup kind) ∧
    Kept s (guarded s base work item request lookup kind) ∧
    (guarded s base work item request lookup kind).regs.get? .PC = some (sitePC base (guardTarget kind)) := by
  let a := advanceData s (sitePC base 15) .x26 work
  let b := advanceData a (sitePC base 16) .x9 item
  let c := advanceData b (sitePC base 17) .x18 request
  let d := advanceData c (sitePC base 18) .x19 lookup
  let e := advanceData d (sitePC base 19) .x5 kind
  let f := advanceData e (sitePC base 20) .x17 2#64
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have ke : Kept s e := advance_kept kd _ _ _ rfl
  have kf : Kept s f := advance_kept ke _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] a := by
    have arg : s.regs.get? .x10 = some work := by
      exact a0
    have run := move_register (region s (.refl s) rfl) 14 pc (.Regidx 10) (.Regidx 26) work rfl arg
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have r15 : BodyReplay base stop a [mark base 15] b := by
    have arg : a.regs.get? .x11 = some item := by
      unfold a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a1
    have run := move_register (region a ka rfl) 15 (read_put _ _ _) (.Regidx 11) (.Regidx 9) item rfl arg
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have r16 : BodyReplay base stop b [mark base 16] c := by
    have arg : b.regs.get? .x12 = some request := by
      unfold b a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a2
    have run := move_register (region b kb rfl) 16 (read_put _ _ _) (.Regidx 12) (.Regidx 18) request rfl arg
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop c [mark base 17] d := by
    have arg : c.regs.get? .x13 = some lookup := by
      unfold c b a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a3
    have run := move_register (region c kc rfl) 17 (read_put _ _ _) (.Regidx 13) (.Regidx 19) lookup rfl arg
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have r18 : BodyReplay base stop d [observe (sitePC base 18) (siteAt 18) item] e := by
    have arg : d.regs.get? .x9 = some item := by
      unfold d c b advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put]
    have ram := read _ (kept_put kd .nextPC (fallPC base 18) rfl) rfl
    have addr0 : item + (0 : BitVec 12).signExtend 64 = item := BitVec.add_zero _
    have run := load_dword (region d kd rfl) 18 (read_put _ _ _) (.Regidx 9) (.Regidx 5) 0 item rfl arg
      (by rw [addr0]; exact ram)
    have load : mappedBytes (view p d) item 8 = kind := tag
    have addr : effectiveAddress d (siteAt 18) = item := by
      change (d.regs.get? .x9).getD 0 + (0 : BitVec 12).signExtend 64 = _
      rw [arg]; exact addr0
    dsimp only at run
    rw [observed,addr,addr0,load,registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have r19 : BodyReplay base stop e [mark base 19] f := by
    have run := add_register_immediate (region e ke rfl) 19 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  have r20 : BodyReplay base stop f [mark base 20] (guarded s base work item request lookup kind) := by
    have right : f.regs.get? .x17 = some 2#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have left : f.regs.get? .x5 = some kind := by
      unfold f e advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put]
    have edge : sitePC base 20 + (370 : BitVec 13).signExtend 64 = sitePC base 133 :=
      pc_add base 20 133 _ rfl
    have fall : fallPC base 20 = sitePC base 21 := pc_add base 20 21 _ rfl
    have next := region _ (kept_put kf .nextPC (fallPC base 20) rfl) rfl
    have run := branch_register (region f kf rfl) 20 (read_put _ _ _) next.compressed
      (.Regidx 5) (.Regidx 17) 370 .BNE rfl kind 2#64 left right
      (by rw [edge]; exact site_even next 133)
    have test : branchTaken .BNE kind 2#64 = decide (kind ≠ 2#64) := by
      apply Bool.eq_iff_iff.mpr
      simp [branchTaken]
    dsimp only at run
    rw [test,edge,fall] at run
    unfold guarded guardTarget
    by_cases high : kind ≠ 2#64
    · rw [if_pos high]
      rw [if_pos (decide_eq_true high)] at run
      exact run
    · rw [if_neg high]
      rw [if_neg (by simp [high])] at run
      exact run
  exact ⟨r14.append (r15.append (r16.append (r17.append (r18.append (r19.append r20))))),
    kept_put (kept_put kf .nextPC _ rfl) .PC _ rfl,read_put _ _ _⟩

end Discv5.NodesRecord.RISCV64
