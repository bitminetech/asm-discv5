import ImportedProofs.Discv5OnMessagePacket.RISCV64Opening

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerLocalPath PeerWrite ScheduledCopyPath)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {base : Addr}
  {s : CPU} {m n t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
  {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat}
  {plan : PeerPlan layout ordinary} {tick : Nat} {a b : List Access}

theorem ScheduledLocal.final_eq {x y}
    (left : ScheduledLocal layout ordinary linked base m peers x a n)
    (right : ScheduledLocal layout ordinary linked base m peers y b t) : n = t := by
  induction left generalizing t y b with
  | nil => cases right; rfl
  | cons _ _ _ _ step _ _ _ ih =>
    cases right with
    | cons _ _ _ _ step' _ _ rest =>
      cases (EStateM.Result.ok.inj (step.symm.trans step')).2
      exact ih rest

theorem scalar_final_eq {x y}
    (left : PeerLocalPath layout ordinary m peers x n)
    (right : PeerLocalPath layout ordinary m peers y t) : n = t := by
  induction left generalizing t y with
  | nil => cases right; rfl
  | cons step _ _ ih =>
    cases right with
    | cons step' _ rest =>
      cases step.symm.trans step'
      exact ih rest

section
open Discv5.Copy.RISCV64 (Retires sites siteBound)
open Discv5.LoadBE.RISCV64 (Site)

private theorem sameSite {a b : Discv5.LoadBE.RISCV64.Site} (aIn : a ∈ Discv5.Copy.RISCV64.sites) (bIn : b ∈ Discv5.Copy.RISCV64.sites)
    (offset : a.offset = b.offset) : a = b := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at aIn bIn
  rcases aIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem siteOffset {base : Addr} {a b : Discv5.LoadBE.RISCV64.Site} (aIn : a ∈ Discv5.Copy.RISCV64.sites) (bIn : b ∈ Discv5.Copy.RISCV64.sites)
    (pc : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp pc)
  have fitA : a.offset < 2 ^ 64 := by have h := siteBound aIn; omega
  have fitB : b.offset < 2 ^ 64 := by have h := siteBound bIn; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitA, Nat.mod_eq_of_lt fitB] at same
  exact sameSite aIn bIn same

private theorem copy_one {xs ys}
    (left : Retires base m xs n) (right : Retires base m ys t)
    (one : xs.length = 1) (two : ys.length = 1) : n = t := by
  cases left with
  | done => contradiction
  | next x hx pc _ _ step _ rest =>
    cases right with
    | done => contradiction
    | next y hy pc' _ _ step' _ rest' =>
      cases siteOffset hx hy (Option.some.inj (pc.symm.trans pc'))
      cases step.symm.trans step'
      cases rest <;> cases rest' <;> first | rfl | simp at one two

theorem copy_final_eq {x y}
    (left : ScheduledCopyPath layout ordinary base m peers x n)
    (right : ScheduledCopyPath layout ordinary base m peers y t) : n = t := by
  induction left generalizing t y with
  | nil => cases right; rfl
  | cons step _ ih =>
    cases right with
    | cons step' rest =>
      cases copy_one step step' rfl rfl
      exact ih rest
end

theorem PrefixRun.final_eq
    (left : PrefixRun layout ordinary linked s packet header m plan tick n)
    (right : PrefixRun layout ordinary linked s packet header m plan tick t) : n = t := by
  obtain ⟨_,setup,guard⟩ := left
  obtain ⟨_,setup',guard'⟩ := right
  cases setup.final_eq setup'
  exact scalar_final_eq guard guard'

theorem ShortRun.final_eq
    (left : ShortRun layout ordinary linked s plan tick m n a)
    (right : ShortRun layout ordinary linked s plan tick m t b) : n = t := by
  obtain ⟨_,_,_,reject,restore,last,_⟩ := left
  obtain ⟨_,_,_,reject',restore',last',_⟩ := right
  cases reject.final_eq reject'
  cases restore.final_eq restore'
  exact last.final_eq last'

end Discv5.MessageDecrypt.RISCV64
