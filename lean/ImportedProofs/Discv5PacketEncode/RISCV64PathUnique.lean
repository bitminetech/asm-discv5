import ImportedProofs.Discv5PacketEncode.RISCV64ChildCost

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


open Discv5.LogDistance.RISCV64 (Site)

private theorem same_index {i j : Site} (first : i ∈ sites linked) (second : j ∈ sites linked)
    (same : base + BitVec.ofNat 64 i.offset = base + BitVec.ofNat 64 j.offset) : i = j := by
  have unique : ((sites linked).map (fun v => BitVec.ofNat 64 v.offset)).Nodup := by
    cases linked <;> decide +kernel
  have ordered := List.pairwise_iff_getElem.mp (List.pairwise_map.mp unique)
  have equal := (BitVec.add_right_inj base).mp same
  obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp first
  obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp second
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · have h := ordered a b ha hb lt
    rw [ea,eb] at h
    exact False.elim (h equal)
  · subst b; exact ea.symm.trans eb
  · have h := ordered b a hb ha gt
    rw [ea,eb] at h
    exact False.elim (h equal.symm)

theorem BodyReplay.same_length {xs ys : LocalTrace} {t u : Machine}
    (one : BodyReplay linked base stop s xs t) (two : BodyReplay linked base stop s ys u)
    (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction one generalizing ys u with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next site member pc _ _ _ effect _ ih =>
    cases two with
    | done => simp at size
    | next other secondMember pc' _ _ _ effect' rest =>
      have eq := same_index member secondMember (Option.some.inj (pc.symm.trans pc'))
      cases eq
      cases effect.symm.trans effect'
      obtain ⟨endState,tail⟩ := ih rest (Nat.succ.inj size)
      exact ⟨endState,congrArg (_ :: ·) tail⟩

end Discv5.PacketEncode.RISCV64
