import ImportedProofs.Discv5PacketEncode.ARM64ChildCost

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem Path.same_length {xs ys : LocalTrace} {t u : State}
    (one : Path base calls s xs t) (two : Path base calls s ys u)
    (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction one generalizing ys u with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | more => simp at size
  | more _ hit _ ih =>
    cases two with
    | done => simp at size
    | more _ hit' rest =>
      cases Option.some.inj (hit.symm.trans hit')
      obtain ⟨endState,tail⟩ := ih rest (Nat.succ.inj size)
      exact ⟨endState,congrArg (_ :: ·) tail⟩

end Discv5.PacketEncode.ARM64
