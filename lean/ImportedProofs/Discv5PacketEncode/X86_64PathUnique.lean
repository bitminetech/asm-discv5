import ImportedProofs.Discv5PacketEncode.X86_64ChildCost

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}


private theorem same_index {i j : Site} (same : sitePC base i = sitePC base j) : i = j := by
  have unique : (offsets.map (BitVec.ofNat 64)).Nodup := by decide +kernel
  have ordered := List.pairwise_iff_getElem.mp (List.pairwise_map.mp unique)
  have left : i.val < offsets.length := i.isLt
  have right : j.val < offsets.length := j.isLt
  have equal := (BitVec.add_right_inj base).mp same
  rw [getElem!_pos offsets i.val left,getElem!_pos offsets j.val right] at equal
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (ordered _ _ left right lt equal)
  · exact Fin.ext eq
  · exact False.elim (ordered _ _ right left gt equal.symm)

private theorem pc_of_fetch {op : Instr} {i : Site}
    (hit : fetch base s i = some op) : s.rip = sitePC base i := by
  by_contra h
  simp [fetch,h] at hit

theorem Path.same_length {xs ys : LocalTrace} {t u : Cpu}
    (one : Path base s xs t) (two : Path base s ys u)
    (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction one generalizing ys u with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | more => simp at size
  | more i _ hit _ ih =>
    cases two with
    | done => simp at size
    | more j _ hit' rest =>
      have index := same_index ((pc_of_fetch hit).symm.trans (pc_of_fetch hit'))
      cases index
      cases Option.some.inj (hit.symm.trans hit')
      obtain ⟨endState,tail⟩ := ih rest (Nat.succ.inj size)
      exact ⟨endState,congrArg (_ :: ·) tail⟩

end Discv5.PacketEncode.X86_64
