import Proofs.Discv5HandleMessageRISCV64Prepare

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

variable {s t : Machine} {base : Address}
variable {stop : Address} {u : Machine} {xs ys : List Access}

open Discv5.LogDistance.RISCV64 (Site)

private theorem same_local {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites)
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

private theorem same_instruction {a b : Site} (ha : Listed a) (hb : Listed b)
    (eq : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset)
    (fetch : a.encoding.fetchResult = b.encoding.fetchResult) : a = b := by
  have atCall (z : Binary) : (decoderSite z).offset = 128 := by cases z <;> rfl
  have localNe {site : Site} (member : site ∈ sites) (ne : site.offset ≠ 128) :
      BitVec.ofNat 64 site.offset ≠ BitVec.ofNat 64 128 := by
    have fit := (image_site member).1.2
    change site.offset + site.encoding.width ≤ 314 at fit
    intro h
    apply ne
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show 128 < 2^64 by decide)] using congrArg BitVec.toNat h
  rcases ha with ⟨left,nh⟩ | ⟨u,rfl⟩ <;> rcases hb with ⟨right,nk⟩ | ⟨v,rfl⟩
  · exact same_local left right eq
  · rw [atCall] at eq
    exact False.elim (localNe left nh ((BitVec.add_right_inj base).mp eq))
  · rw [atCall] at eq
    exact False.elim (localNe right nk ((BitVec.add_right_inj base).mp eq.symm))
  · cases u <;> cases v <;> first | rfl | simp [decoderSite,Encoding.fetchResult] at fetch

theorem BodyReplay.segment_unique (left : BodyReplay base stop s xs t)
    (right : BodyReplay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next site ha pc _ fetched _ retired _ ih =>
    cases right with
    | done => simp at size
    | next other hb pc' _ fetched' _ retired' tail =>
      rw [fetched] at fetched'
      have eq := same_instruction ha hb (Option.some.inj (pc.symm.trans pc')) (by injection fetched')
      subst other
      rw [retired] at retired'
      cases retired'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

end Discv5.HandleMessage.RISCV64
