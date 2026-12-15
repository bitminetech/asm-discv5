import ImportedProofs.Discv5ENRDecode.RISCV64.DigestEntry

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

namespace HashCall

theorem At.digest_frame (a : At linked s .signedContent n u)
    (b : Buffers s input size) (effect : Effect u v) :
    ∀ x, ¬(childSpace s).Contains x → ¬(Region.mk (scratchPtr s 440) 32).Contains x →
      v.mem.cells x = u.mem.cells x := by
  intro x free away
  apply effect.frame
  · exact fun hit => free (wrapper_inside b a.sp x hit)
  · exact fun hit => free (inner_inside b a.sp x hit)
  · rw [output, a.dst]
    exact away

theorem At.digest_id (a : At linked s .signedContent n u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (effect : Effect u v) :
    octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32 := by
  apply List.map_congr_left
  intro i hi
  have live := caller_region_contains_offset _ b.output.valid i
    (show i < 3208 from (List.mem_range.mp hi).trans_le (by decide))
  have cell : v.mem.cells (s.reg 12 + BitVec.ofNat 64 i) = u.mem.cells (s.reg 12 + BitVec.ofNat 64 i) :=
    a.digest_frame b effect _ (fun hit => b.outputStack _ ⟨live, b.children _ hit⟩)
      (fun hit => b.scratchOutput _ ⟨b.work_inside enough (by decide) _ hit, live⟩)
  rw [read8_of_cell _ cell]

theorem At.digest_sig (a : At linked s .signedContent n u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (effect : Effect u v) :
    octets v.mem (scratchPtr s 8) 64 = octets u.mem (scratchPtr s 8) 64 := by
  apply List.map_congr_left
  intro i hi
  have sig := caller_region_contains_offset _ (regionSlice_valid _ 8 64 b.scratch.valid
    (by change _ ≤ size; omega)) i (List.mem_range.mp hi)
  have sep := regionSlices_disjoint _ 8 64 440 32 b.scratch.valid (by decide) (by change _ ≤ size; omega)
  have cell : v.mem.cells (scratchPtr s 8 + BitVec.ofNat 64 i) =
      u.mem.cells (scratchPtr s 8 + BitVec.ofNat 64 i) :=
    a.digest_frame b effect _
      (fun hit => b.scratchStack _ ⟨b.work_inside enough (slotIndex := 8) (n := 64) (by decide) _ sig,
        b.children _ hit⟩) (fun hit => sep _ ⟨sig, hit⟩)
  rw [read8_of_cell _ cell]

end HashCall

end Discv5.ENRDecode.RISCV64
