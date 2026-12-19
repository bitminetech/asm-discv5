import ImportedProofs.Discv5ENRDecode.RISCV64.DigestPreserve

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

open EthLib.Serialization.Rlp (encode)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Discv5.Hash.RISCV64 (hashMessage)

structure Digested (linked : LinkedImage) (s u v : CPU) (input : ByteList) (rows : Array Record)
    (record : Enr) : Prop where
  state : ScanState linked s input rows v
  frame : AuthFrame s u v
  pc : v.pc = linkedAddress linked + 970#64
  id : octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32
  signature : octets v.mem (scratchPtr s 8) 64 = record.signature.data.toList
  digest : ∃ data, encode record.content = .ok data ∧
    octets v.mem (scratchPtr s 440) 32 = (keccak256 data).toList

theorem Signed.digest {place : Discv5.Copy.RISCV64.Placement}
    (h : Signed linked s t u input rows record) (small : input.bytes.size ≤ 300)
    (map : HashCall.Mapping layout ram place linked start s .signedContent (signedSize input.bytes rows))
    (host : ScanHost layout ram linked start s input size placement) (image : HashCall.Image linked s)
    (here : Live layout ram start s m u) (time : peers.length = 6)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    ∃ ready out events v, NativeLocal layout ram linked m peers (digestPlan linked).obs ready ∧
      HashCall.At linked s .signedContent (signedSize input.bytes rows) (digestEntry linked u) ∧
      HashCall.Checked (HashCall.binding linked) (digestEntry linked u) env tick ready events out ∧
      Live layout ram start s out v ∧ Digested linked s t v input rows record := by
  obtain ⟨path, st, mem, a⟩ := h.enter small
  obtain ⟨ready, first, entered⟩ := LocalRun.scheduled path host.platform here time
  obtain ⟨out, events, final, run, live, state, effect, frame, returned, _, digest⟩ :=
    map.run host image a st entered env tick
  have keep : AuthFrame s u (digestEntry linked u) := by intro x _ _ _; rw [mem]
  refine ⟨ready, out, events, final, first, a, run, live, state, h.frame.trans (keep.trans frame),
    ?_, ?_, ?_, _, h.preimage small, digest⟩
  · rw [returned, HashCall.Purpose.site, resumePC, callPC, BitVec.add_assoc]; rfl
  · rw [a.digest_id host.buffers host.enough effect, mem, h.id]
  · rw [a.digest_sig host.buffers host.enough effect, mem, h.signature]

end Discv5.ENRDecode.RISCV64
