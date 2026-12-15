import ImportedProofs.Discv5ENRDecode.RISCV64.SuffixEntry
import ImportedProofs.Discv5ENRDecode.RISCV64.PointBytes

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

theorem AfterHeader.rebuilt (h : AfterHeader linked s u input rows)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) (small : input.bytes.size ≤ 300)
    (required : RequiredRecord input.bytes rows record key)
    (writes : ScratchWrite s u v (suffixSlot input.bytes rows) (contentSize input.bytes rows))
    (bytes : octets v.mem (scratchPtr s (suffixSlot input.bytes rows)) (contentSize input.bytes rows) =
      (List.range (contentSize input.bytes rows)).map (fun i => input.bytes.data[contentStart rows + i]!)) :
    ∃ data, encode record.content = .ok data ∧
      octets v.mem (scratchPtr s 72) (signedSize input.bytes rows) = data.data.toList := by
  obtain ⟨header, prefixOk, encoded⟩ := required.signed parsed shape small
  refine ⟨_, encoded, ?_⟩
  have head := writes.earlier b enough ((suffix_space small).trans (by decide))
    (j := 72) (n := headerSize input.bytes rows) (by exact Nat.le_refl _)
  have tail : octets v.mem (scratchPtr s (suffixSlot input.bytes rows)) (contentSize input.bytes rows) =
      (wireRowBytes input.bytes (suffixRow input.bytes rows)).data.toList :=
    bytes.trans (row_bytes (content_extent parsed shape).le)
  have address : scratchPtr s 72 + BitVec.ofNat 64 (headerSize input.bytes rows) =
      scratchPtr s (suffixSlot input.bytes rows) := by
    rw [suffixSlot, scratchPtr, scratchPtr, BitVec.add_assoc, BitVec.ofNat_add]
  rw [signedSize, Point.octets_append, head, h.content, address, tail, header_encoded small prefixOk]
  simp [List.map_map, Function.comp_def]

structure Signed (linked : LinkedImage) (s u v : CPU) (input : ByteList) (rows : Array Record)
    (record : Enr) : Prop where
  state : ScanState linked s input rows v
  frame : AuthFrame s u v
  pc : v.pc = linkedAddress linked + 948#64
  ptr : v.reg 10#5 = scratchPtr s (72 + signedSize input.bytes rows)
  id : octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32
  signature : octets v.mem (scratchPtr s 8) 64 = record.signature.data.toList
  content : ∃ data, encode record.content = .ok data ∧
    octets v.mem (scratchPtr s 72) (signedSize input.bytes rows) = data.data.toList

end Discv5.ENRDecode.RISCV64
