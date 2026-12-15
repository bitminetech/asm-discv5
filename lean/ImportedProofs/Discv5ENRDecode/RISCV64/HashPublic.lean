import ImportedProofs.Discv5ENRDecode.RISCV64.HashRun

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.Hash.RISCV64 (SameHashPublic keccak_public hash_observations_public)

theorem native_public {layoutB : TranslatedMemory} {ramB : Addr → Prop}
    {left : HashSchedule layout ram kind s} {right : HashSchedule layoutB ramB kind t}
    {a b : List Access} {first last : RegisterMachine}
    (same : SameHashPublic s t) (selected : s.reg 13 ≠ 0)
    (l : HashNativeRun layout ram kind s left m a out)
    (r : HashNativeRun layoutB ramB kind t right first b last) : a = b := by
  cases l with
  | performed _ digest ready _ =>
    cases r with
    | performed _ other readyB _ =>
      apply hash_observations_public same
      cases digest with
      | sha eq => exact False.elim (selected eq)
      | keccak k _ msg _ _ obs _ =>
        cases other with
        | sha eq => exact False.elim (selected (same.select.mpr eq))
        | keccak k' _ msgB _ _ obsB _ =>
          rw [obs, obsB]
          exact congrArg (fun trace => trace.flatMap nativeObservation)
            (keccak_public same ready readyB rfl rfl msg msgB)

theorem Run.same {layoutB : TranslatedMemory} {ramB : Addr → Prop}
    {a b : List Access} {first last : RegisterMachine}
    {other : Nat → Option (PeerWrite layoutB ramB)} {atB : Nat}
    (l : Run kind s env tick m a out) (r : Run kind t other atB first b last)
    (same : SameHashPublic s t) (selected : s.reg 13 ≠ 0) :
    a = b ∧ cost kind s = cost kind t := by
  have publicView : SameHashPublic (hashCallView layout s s) (hashCallView layoutB t t) :=
    ⟨same.source, same.count, same.output, same.select, same.stack, same.continuation⟩
  exact ⟨native_public publicView selected l r, same_cost kind same⟩

theorem scoped_cost (layout : TranslatedMemory) (kind : Discv5.Hash.RISCV64.LinkedImage) (u : CPU) :
    cost kind (hashCallView layout u u) = cost kind u :=
  same_cost kind ⟨rfl, rfl, rfl, Iff.rfl, rfl, rfl⟩

theorem Effect.cursor (e : Effect u v) (cur : Cursor s u input rows) : Cursor s v input rows := by
  apply cur.keep
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e.result.sp
  · exact e.result.saved (9, 16) (by decide) (by decide)
  · exact e.result.saved (18, 24) (by decide) (by decide)
  · exact e.result.saved (19, 32) (by decide) (by decide)
  · exact e.result.saved (20, 40) (by decide) (by decide)
  · exact e.result.saved (21, 48) (by decide) (by decide)
  · exact e.result.saved (22, 56) (by decide) (by decide)

end HashCall

end Discv5.ENRDecode.RISCV64
