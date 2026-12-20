import ImportedProofs.Discv5ENRDecode.RISCV64.HashLimit
import Proofs.Discv5IDVerifyRISCV64HashKeccak

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

namespace HashCall

open Discv5.Hash.RISCV64 (wrappedAddress wrapperFrame keccak_hash_within)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)

theorem Mapping.cover {place : Discv5.Copy.RISCV64.Placement} {which : Purpose} {es : List Access}
    (map : Mapping layout ram place linked start s which n)
    (code : ∀ i < 102, layout.observed (hashAddress linked + BitVec.ofNat 64 i))
    (site : At linked s which n u)
    (run : Run (binding linked) u env tick m es out) :
    ∀ a ∈ es, a.Within layout.observed := by
  have loc := template_at linked s site.valid
  have same := site.same loc
  have grant := map.copy
  apply keccak_hash_within run (show u.reg 13 ≠ 0 from by rw [site.mode]; decide)
  · rw [bound_hash] at code
    exact code
  · exact grant.codeObserved
  · change ∀ i < (u.reg 11).toNat, layout.observed (u.reg 10 + BitVec.ofNat 64 i)
    rw [same.source, same.count]
    exact fun i hi => grant.sourceObserved _ (zero_region_byte grant.sourceFit hi)
  · change ∀ i < (u.reg 11).toNat, layout.observed (wrapperFrame u + 136#64 + BitVec.ofNat 64 i)
    rw [same.frame, same.count]
    exact fun i hi => grant.targetObserved _ (zero_region_byte grant.targetFit hi)

end HashCall

end Discv5.ENRDecode.RISCV64
