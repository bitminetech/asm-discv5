import ImportedProofs.Secp256k1Sign.InitBadLaunchX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Discv5.Zero.X86_64 (ImageLoaded codeExtent returnSlot outputExtent continuation)

def entered := invoke plan.link args .stage (startCPU cpu)

def zeroGrant : Zero.X86_64.Grants :=
  ⟨fun q => 1048576 ≤ q.toNat,fun q => q.toNat < 1048576,
    fun q => 917568 ≤ q.toNat ∧ q.toNat < 919664⟩

theorem zero_loaded : ImageLoaded 2091072 entered.mem := by
  have same (i : Nat) (hi : i < 11) :
      entered.mem.read (2091072#64 + BitVec.ofNat 64 i) =
        Discv5.Zero.X86_64.image[i]!.toBitVec := by
    have off := off_link (b := 2091072) (n := 11) (by decide) (by decide)
    have saved : Outside cpu (2091072#64 + BitVec.ofNat 64 i) := by
      apply outside_save
      right
      rw [location (by omega)]
      omega
    have h := (launch.stage.sitePC.push_keeps (l := plan.link) off i hi).trans (launch.outside _ saved)
    apply Eq.trans h
    change ram.read (2091072#64 + BitVec.ofNat 64 i) = _
    rw [high (by decide) (by omega),contents,
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  unfold ImageLoaded Discv5.Zero.X86_64.memoryImage
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  change UInt8.ofBitVec (entered.mem.read (2091072#64 + BitVec.ofNat 64 i)) = _
  rw [same i hj,getElem!_pos _ i hj]

theorem stage_accessible (s : Cpu) (stage : Staging args s)
    (loaded : ImageLoaded 2091072 (invoke plan.link args .stage s).mem) :
    Zero.X86_64.InitAccess zeroGrant (invoke plan.link args .stage s) := by
  let entered := invoke plan.link args .stage s
  have code : codeExtent entered = ⟨2091072,11⟩ := rfl
  have back : continuation entered = 2097193 := pushed plan.link .stage args _
  have slot : returnSlot entered = ⟨917496,8⟩ := by
    change (⟨s.regs.get .rsp - 8#64,8⟩ : Discv5.Baseline.Region) = _
    rw [stage.sitePC.stack]
    rfl
  have dest : outputExtent entered = ⟨917568,2096⟩ := by
    change (⟨s.regs.get .rdi,(s.regs.get .rsi).toNat⟩ :
      Discv5.Baseline.Region) = _
    rw [stage.dst,stage.len]
    rfl
  refine ⟨loaded,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [code]; unfold Discv5.Baseline.Region.Valid; decide
  · rw [dest]; unfold Discv5.Baseline.Region.Valid; decide
  · rw [slot]; unfold Discv5.Baseline.Region.Valid; decide
  · rw [code,dest]
    intro a h k
    change 2091072 ≤ a.toNat ∧ a.toNat < 2091083 at h
    change 917568 ≤ a.toNat ∧ a.toNat < 919664 at k
    omega
  · rw [slot,dest]
    intro a h k
    change 917496 ≤ a.toNat ∧ a.toNat < 917504 at h
    change 917568 ≤ a.toNat ∧ a.toNat < 919664 at k
    omega
  · rw [back]; decide
  · rw [back]; change 1048576 ≤ 2097193; decide
  · rw [code,back]; unfold Discv5.Baseline.Region.Contains; decide
  · rw [code]
    intro a h
    change 2091072 ≤ a.toNat ∧ a.toNat < 2091083 at h
    exact ⟨show 1048576 ≤ a.toNat by omega,canonical_low _ (by omega)⟩
  · rw [dest]
    intro a h
    change 917568 ≤ a.toNat ∧ a.toNat < 919664 at h
    exact ⟨h,canonical_low _ (by omega)⟩
  · rw [slot]
    intro a h
    change 917496 ≤ a.toNat ∧ a.toNat < 917504 at h
    exact ⟨show a.toNat < 1048576 by omega,canonical_low _ (by omega)⟩

def zero_loan : ZeroLoan plan .stage (startCPU cpu) := ⟨zeroGrant,stage_accessible _ launch.stage zero_loaded⟩

end Discv5.Init.X86_64.Example
