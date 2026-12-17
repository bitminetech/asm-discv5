import ImportedProofs.Discv5RequestDispatch.Buffer

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint)
open Copy.ARM64 (readBytes readBytes_length)

structure Transfer (l : Layout) (dst src : Word) (n : Nat) : Prop where
  output : Within ⟨dst,n⟩ l.stateArea
  input : (⟨src,n⟩ : Region).Valid
  apart : (⟨src,n⟩ : Region).Disjoint ⟨dst,n⟩

structure Copied (l : Layout) (code : Address → Prop) (dst src : Word) (n : Nat)
    (m t : Memory) : Prop where
  bytes : readBytes t dst n = readBytes m src n
  stable : ∀ q, footprint l code q → ¬ (⟨dst,n⟩ : Region).Contains q → t.read8 q = m.read8 q

variable {l : Layout} {i : Input} {code : Address → Prop} {dst src : Word} {n : Nat} {m t : Memory}

theorem Copied.byte (h : Copied l code dst src n m t) (j : Nat) (hj : j < n) :
    t.read8 (dst+BitVec.ofNat 64 j) = m.read8 (src+BitVec.ofNat 64 j) := by
  rw [← Reply.read_index _ _ _ _ hj,← Reply.read_index m _ n _ hj]
  exact List.getElem_of_eq h.bytes (by rwa [readBytes_length])

theorem Transfer.text (d : Transfer l dst src n) (g : Space l i code)
    {r : Baseline.Region} (img : ∀ q, r.Contains q → code q) : r.Disjoint ⟨dst,n⟩ :=
  fun q a b => (g.text q (img q a)).2 (.inr (.inl (d.output.2 q b)))

theorem Transfer.area (d : Transfer l dst src n) (j : Nat) (hj : j < n) :
    footprint l code (dst + BitVec.ofNat 64 j) := by
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inl
  apply d.output.2
  have v : dst.toNat+n ≤ 2^64 := d.output.1
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show dst.toNat+j < 2^64 by omega)]
  omega

end Discv5.RequestDispatch
