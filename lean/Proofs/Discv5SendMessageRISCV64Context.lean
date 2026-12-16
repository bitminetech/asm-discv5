import Proofs.Discv5SendMessageRISCV64Steps

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def mark (base : Address) (i : SiteIndex) := observe (sitePC base i) (siteAt i) 0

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
  change (siteAt i).offset + _ ≤ 316 at fit
  have bound : base.toNat + 316 ≤ 2^64 := h.valid
  have width : 0 < (siteAt i).encoding.width := by cases (siteAt i).encoding <;> simp [Encoding.width]
  have align := h.alignment
  rw [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

def contextTrace (base work : Address) :=
  [mark base 14,mark base 15,mark base 16,observe (sitePC base 17) (siteAt 17) (work+8)]

def contextState (s : Machine) (base work peer endpoint state : Address) :=
  let a := advanceData s (sitePC base 15) .x26 work
  let b := advanceData a (sitePC base 16) .x9 peer
  let c := advanceData b (sitePC base 17) .x18 endpoint
  advanceData c (sitePC base 18) .x21 state

theorem context_run {p : Placement} {s : Machine} {base stop work peer endpoint state : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (work+8))
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (a0 : s.regs.get? .x10 = some work) (a1 : s.regs.get? .x11 = some peer)
    (a2 : s.regs.get? .x12 = some endpoint)
    (pointer : mappedBytes (view p s) (work+8) 8 = state) :
    let t := contextState s base work peer endpoint state
    BodyReplay base stop s (contextTrace base work) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base 18) := by
  let a := advanceData s (sitePC base 15) .x26 work
  let b := advanceData a (sitePC base 16) .x9 peer
  let c := advanceData b (sitePC base 17) .x18 endpoint
  let d := advanceData c (sitePC base 18) .x21 state
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] a := by
    have arg : s.regs.get? .x10 = some work := by
      exact a0
    have run := move_register (region s (.refl s) rfl) 14 pc (.Regidx 10) (.Regidx 26) work rfl arg
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have r15 : BodyReplay base stop a [mark base 15] b := by
    have arg : a.regs.get? .x11 = some peer := by
      unfold a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a1
    have run := move_register (region a ka rfl) 15 (read_put _ _ _) (.Regidx 11) (.Regidx 9) peer rfl arg
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have r16 : BodyReplay base stop b [mark base 16] c := by
    have arg : b.regs.get? .x12 = some endpoint := by
      unfold b a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide)]
      exact a2
    have run := move_register (region b kb rfl) 16 (read_put _ _ _) (.Regidx 12) (.Regidx 18) endpoint rfl arg
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop c [observe (sitePC base 17) (siteAt 17) (work+8)] d := by
    have arg : c.regs.get? .x26 = some work := by
      unfold c b a advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put]
    have ram := read _ (kept_put kc .nextPC (fallPC base 17) rfl) rfl
    have addr0 : work + (8 : BitVec 12).signExtend 64 = work + 8 := rfl
    have run := load_dword (region c kc rfl) 17 (read_put _ _ _) (.Regidx 26) (.Regidx 21) 8 work rfl arg ram
    have load : mappedBytes (view p c) (work+8) 8 = state := pointer
    have addr : effectiveAddress c (siteAt 17) = work+8 := by
      change (c.regs.get? .x26).getD 0 + (8 : BitVec 12).signExtend 64 = _
      rw [arg]; exact addr0
    dsimp only at run
    rw [observed,addr,addr0,load,registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  exact ⟨r14.append (r15.append (r16.append r17)),kd,read_put _ _ _⟩

end Discv5.SendMessage.RISCV64
