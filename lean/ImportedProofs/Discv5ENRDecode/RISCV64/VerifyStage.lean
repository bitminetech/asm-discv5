import ImportedProofs.Discv5ENRDecode.RISCV64.Authentication

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

open Discv5.Imported.Secp256k1Verify.RISCV64 (nativeInput NativeResult acceptedBound CurveConstants)
open EthLib.Serialization.Rlp (encode)
variable {a w : CPU} {initial : Memory} {data : ByteArray} {d : Decision}

structure Verification (linked : LinkedImage) (s u : CPU) (record : Enr) (key : ByteArray)
    (groups : List (List Access)) (d : Decision) : Prop where
  ready : Verifier.Arguments linked s (verifyEntry linked u)
  curve : CurveConstants (verifyEntry linked u)
  run : ∃ w, Verifier.Path (verifyEntry linked u) groups w ∧ NativeResult (verifyEntry linked u) w ∧
    (d = .error ↔ w.reg 10#5 ≠ 0#64)
  preimage : ∃ data, encode record.content = .ok data ∧
    nativeInput (verifyEntry linked u) = verifyInput key data record ∧
    (d = .accepted ↔ validSignature key data record = true)
  bound : groups.length ≤ acceptedBound

structure VerifyStage (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (m : RegisterMachine) (peers : List (Option (PeerWrite layout ram)))
    (groups : List (List Access)) (d : Decision) (out : RegisterMachine) : Prop where
  run : ∃ before after pre body post, peers = pre ++ body ++ post ∧
    pre.length = 5 ∧ body.length = groups.length ∧ post.length = (d.plan linked s).steps ∧
    NativeLocal layout ram linked m pre (verifyPlan linked).obs before ∧
    Verifier.Native layout ram before body (resumePC linked 986) groups after ∧
    NativeLocal layout ram linked after post (d.plan linked s).obs out

theorem Digested.verify (h : Digested linked s t u input rows record)
    (id : HashCall.Identified linked s a t input rows record key)
    (result : ScanResult s a input rows initial record key)
    (env : ScanHost layout ram linked start s input size placement)
    (host : Verifier.Host layout linked s size) (here : Live layout ram start s m u) :
    ∃ groups d, Verification linked s u record key groups d ∧
      ∀ pre body post : List (Option (PeerWrite layout ram)), pre.length = 5 →
        body.length = groups.length → post.length = (d.plan linked s).steps →
        ∃ out v, VerifyStage layout ram linked s m (pre ++ body ++ post) groups d out ∧
          Live layout ram start s out v ∧ AuthOutcome linked s a v input size rows record key ∧
          ∀ other z, Verifier.Path (verifyEntry linked u) other z →
            other.length = groups.length ∧
            VerifyStage layout ram linked s m (pre ++ body ++ post) other d out := by
  obtain ⟨setup, st, _, args⟩ := h.enter
  obtain ⟨data, encoded, eq⟩ := h.input_bytes id result env.buffers env.enough
  have perm : SamePermission s (verifyEntry linked u) :=
    fun x => (here.perms x).trans (setup.permissions x)
  obtain ⟨entry, curve⟩ := args.admit env.buffers env.enough host.mapped st.frozen perm st.permissions
  obtain ⟨groups, returned, path, res, bound⟩ := Verifier.complete entry curve
  have rights : SamePermission s returned := by
    intro x
    apply (perm x).trans
    have stable {base : Addr} {v z : CPU} {events : List (List Access)}
        (run : Crypto.RISCV64.Linked.Replay (Discv5.Imported.Secp256k1Verify.RISCV64.images base)
          v events z) : SamePermission v z := by
      induction run with
      | nil => exact fun _ => rfl
      | @step before after r op rest fetched permit tail ih =>
        exact fun p => (op.permissions before p).symm.trans (ih p)
    exact stable path.replay x
  obtain ⟨d, final, tail, failed, yes, answer⟩ :=
    h.finish id result env.buffers env.enough env.entry eq encoded path res rights
  refine ⟨groups, d, ⟨args, curve, ⟨_, path, res, failed⟩, ⟨data, encoded, eq, yes⟩, bound⟩, ?_⟩
  intro pre body post p q r
  obtain ⟨before, first, entered⟩ := LocalRun.scheduled setup env.platform here p
  obtain ⟨after, native, resumed⟩ := path.schedule env.platform.toPeerPlatform entered
    (host.covers args env.buffers env.enough) q
  obtain ⟨out, last, live⟩ := LocalRun.scheduled tail env.platform resumed r
  have actual := native
  rw [args.link] at actual
  refine ⟨out, final, ⟨before, after, pre, body, post, rfl, p, q, r, first, actual, last⟩, live, answer, ?_⟩
  intro other z alt
  obtain ⟨length, swapped⟩ := path.rejoin env.platform.toPeerPlatform entered
    (host.covers args env.buffers env.enough) q native resumed alt
  rw [args.link] at swapped
  exact ⟨length, before, after, pre, body, post, rfl, p, q.trans length.symm, r, first, swapped, last⟩

end Discv5.ENRDecode.RISCV64
