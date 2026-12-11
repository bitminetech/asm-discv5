import ImportedProofs.Discv5RandomRISCV64.BlockResult

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def clampTicks (n : Nat) : Nat := if n < 32 then 3 else 2

theorem clamp_length (s : CPU) : (clampSites s).length = clampTicks (remaining s) := by
  unfold clampSites clampTicks remaining
  by_cases small : (s.reg 19#5).toNat < 32 <;> simp [small]

def blockBudget (n : Nat) : Nat :=
  21 + 1 + callSteps 40 + clampTicks n + 1 + 2 + 1 + (7 * min n 32 + 2) + 2

def loopBudget (n : Nat) : Nat :=
  if _h : n = 0 then 1 else blockBudget n + loopBudget (n - min n 32)
termination_by n
decreasing_by exact Reference.chunk_decreases _ (by omega)

theorem budget_empty : loopBudget 0 = 1 := by rw [loopBudget]; rfl

theorem budget_block {n : Nat} (positive : n ≠ 0) :
    loopBudget n = blockBudget n + loopBudget (n - min n 32) := by
  rw [loopBudget, dif_neg positive]

def BlockSchedule.peers {layout : TranslatedMemory} {ordinary : Addr → Prop} {s : CPU}
    (plan : BlockSchedule layout ordinary s) : List (Option (PeerWrite layout ordinary)) :=
  plan.prepare ++ [plan.shaJAL] ++ plan.sha ++ plan.clamp ++ [plan.sub] ++ plan.args ++
    [plan.copyJAL] ++ plan.copy ++ plan.resume

theorem BlockSchedule.length {layout : TranslatedMemory} {ordinary : Addr → Prop} {s : CPU}
    (plan : BlockSchedule layout ordinary s) :
    plan.peers.length = blockBudget (remaining s) := by
  simp only [BlockSchedule.peers,List.length_append,List.length_cons,List.length_nil,zero_add,
    plan.prepareTicks,plan.shaTicks,plan.clampTicks,plan.argsTicks,plan.copyTicks,plan.resumeTicks,
    blockBudget,clamp_length,portion]

theorem split_exact {α : Type} (xs : List α) {a b : Nat} (fits : xs.length = a+b) :
    ∃ first rest, first.length = a ∧ rest.length = b ∧ first ++ rest = xs := by
  refine ⟨xs.take a,xs.drop a,?_,?_,List.take_append_drop _ _⟩
  · rw [List.length_take,fits,Nat.min_eq_left (by omega)]
  · rw [List.length_drop,fits]; omega

theorem one_element {α : Type} {xs : List α} (single : xs.length = 1) :
    ∃ a, xs = [a] := by
  cases xs with
  | nil => simp at single
  | cons a xs =>
    have empty : xs.length = 0 := by simp only [List.length_cons] at single; omega
    exact ⟨a,congrArg (a :: ·) (List.length_eq_zero_iff.mp empty)⟩

theorem block_schedule {layout : TranslatedMemory} {ordinary : Addr → Prop} (s : CPU)
    (peers : List (Option (PeerWrite layout ordinary))) (len : peers.length = blockBudget (remaining s)) :
    ∃ plan : BlockSchedule layout ordinary s, plan.peers = peers := by
  let shaTicks := callSteps 40
  let clamp := clampTicks (remaining s)
  let copy := 7 * portion s + 2
  have form : peers.length = 21 + (1 + (shaTicks + (clamp + (1 + (2 + (1 + (copy + 2))))))) := by
    rw [len]
    unfold blockBudget shaTicks clamp copy portion
    omega
  obtain ⟨prep,one,preplen,len₁,merge₀⟩ := split_exact peers form
  obtain ⟨sj,two,sjlen,len₂,merge₁⟩ := split_exact one len₁
  obtain ⟨digest,three,digestlen,len₃,merge₂⟩ := split_exact two len₂
  obtain ⟨clamps,four,clamplen,len₄,merge₃⟩ := split_exact three len₃
  obtain ⟨subp,five,sublen,len₅,merge₄⟩ := split_exact four len₄
  obtain ⟨args,six,argslen,len₆,merge₅⟩ := split_exact five len₅
  obtain ⟨cj,seven,cjlen,len₇,merge₆⟩ := split_exact six len₆
  obtain ⟨copyPeers,tail,copylen,taillen,merge₇⟩ := split_exact seven len₇
  obtain ⟨jSHA,rfl⟩ := one_element sjlen
  obtain ⟨jSUB,rfl⟩ := one_element sublen
  obtain ⟨jCopy,rfl⟩ := one_element cjlen
  have clampLen : clamps.length = (clampSites s).length := clamplen.trans (clamp_length s).symm
  refine ⟨⟨prep,jSHA,digest,clamps,jSUB,args,jCopy,copyPeers,tail,preplen,digestlen,
    clampLen,argslen,copylen,taillen⟩,?_⟩
  unfold BlockSchedule.peers
  rw [List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc,
    List.append_assoc,List.append_assoc,List.append_assoc]
  rw [merge₇,merge₆,merge₅,merge₄,merge₃,merge₂,merge₁,merge₀]

end Discv5.Random.RISCV64
