import ImportedProofs.Discv5PacketEncode.ARM64PathUnique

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


private theorem same_copy {base stop : Address} {t u : State}
    {xs ys : List Copy.ARM64.Observation}
    (one : Copy.ARM64.Replay base stop s xs t)
    (two : Copy.ARM64.Replay base stop s ys u)
    (ret : t.pc = stop) (ret' : u.pc = stop) : t = u := by
  induction one generalizing u ys with
  | done =>
    cases two with
    | done => rfl
    | next _ away => exact False.elim (away ret)
  | next _ away hit _ ih =>
    cases two with
    | done => exact False.elim (away ret')
    | next _ _ hit' rest =>
      cases Option.some.inj (hit.symm.trans hit')
      exact ih rest ret ret'

theorem BlockReplay.unique {t u : State} {e d : BlockTrace}
    (one : BlockReplay base p calls s e t)
    (two : BlockReplay base p calls s d u)
    (size : e.localOps.length = d.localOps.length)
    (site : e.childKey = d.childKey) : t = u := by
  cases one with
  | straight path =>
    cases two with
    | straight path' => exact (path.same_length path' size).1
    | _ => cases site
  | copy path left =>
    cases two with
    | copy path' right =>
      cases (path.same_length path' size).1
      exact same_copy left.run.1 right.run.1 left.run.2.1 right.run.2.1
    | _ => cases site
  | sequence path left =>
    cases two with
    | sequence path' right =>
      cases (path.same_length path' size).1
      exact (StoreBE.ARM64.retires_first_unique left.run.retires right.run.retires
      left.run.returns right.run.returns left.run.first right.run.first).1
    | _ => cases site

end Discv5.PacketEncode.ARM64
