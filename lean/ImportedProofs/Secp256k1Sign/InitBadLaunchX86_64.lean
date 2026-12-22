import ImportedProofs.Secp256k1Sign.InitBadRegionsX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

theorem canonical_low (q : Address) (h : q.toNat < 2^47) : canonical q = true := by
  have z : q >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  rw [canonical,z]
  decide

theorem launch : Launch plan cpu config := by
  refine ⟨placed,rfl,rfl,?_,?_,isolation.config.stage⟩
  · intro j hj
    change ram.read (131072#64 + BitVec.ofNat 64 j) = _
    have here : 131072#64 + BitVec.ofNat 64 j ∈ locations := by
      unfold locations
      exact List.mem_append_left _ (List.mem_append_left _ (inside hj))
    rw [stored _ (.inl here),location (by omega),contents,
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
      if_neg (by omega),
      if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    apply outside_save
    left
    change (131072#64 + BitVec.ofNat 64 j).toNat < 919672
    rw [location (by omega)]
    omega

theorem pool : Pool cpu.mem.read args.pool := by
  intro j hj
  change j < 33 at hj
  change ram.read (2093200#64 + BitVec.ofNat 64 j) = _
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
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,getElem!_pos labels j hj]

theorem off_table (j : Nat) (hj : j < labels.length) :
    Outside cpu (args.pool + BitVec.ofNat 64 j) := by
  change j < 33 at hj
  apply outside_save
  right
  change 919720 ≤ (2093200#64 + BitVec.ofNat 64 j).toNat
  rw [location (by omega)]
  omega

theorem extent_eq : (bytes .linuxNode).length = 371 := by decide +kernel

theorem initial : Text plan cpu := by
  intro j hj
  have total : size plan = 371 := extent_eq
  rw [total] at hj
  change ram.read (2097152#64 + BitVec.ofNat 64 j) = _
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
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rfl

theorem open_text : OpenText plan cpu := by
  have total : size plan = 371 := extent_eq
  refine ⟨initial,?_,?_⟩
  · intro i hi
    rw [total] at hi
    apply outside_save
    right
    change 919720 ≤ (2097152#64 + BitVec.ofNat 64 i).toNat
    rw [location (by omega)]
    omega
  · constructor
    · rw [total]
      exact outside_stage (b := 2097152) (by decide) (by decide)
    · exact fun _ h => h.text

theorem return_pc : Discv5.IDVerify.X86_64.CallerABI.returnPC cpu = 3145728 := by
  let m : Mem := ⟨[(919722,48)]⟩
  have ret : ∀ i : Fin 8, contents (919720 + i.val) = m.read (919720#64 + BitVec.ofNat 64 i.val) :=
    by unfold m; decide +kernel
  refine Eq.trans (b := m.readSize .q 919720) ?_ (by unfold m; decide +kernel)
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  have here : 919720#64 + BitVec.ofNat 64 j ∈ locations := by
    unfold locations
    exact List.mem_append_left _ (List.mem_append_right _ (inside hj))
  change ram.read (919720#64 + BitVec.ofNat 64 j) = _
  rw [stored _ (.inl here),location (by omega)]
  exact ret ⟨j,hj⟩

end Discv5.Init.X86_64.Example
