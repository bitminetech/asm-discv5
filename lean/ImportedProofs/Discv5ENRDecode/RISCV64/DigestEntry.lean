import ImportedProofs.Discv5ENRDecode.RISCV64.SuffixRun
import ImportedProofs.Discv5ENRDecode.RISCV64.HashID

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

def digestEntry (linked : LinkedImage) (u : CPU) := callState linked 966 (Block.at948.out linked u)

def digestPlan (linked : LinkedImage) := plan948 linked +++ jalPlan linked 966

theorem Signed.enter (h : Signed linked s t u input rows record) (small : input.bytes.size ≤ 300) :
    let child := digestEntry linked u
    Follows linked u (digestPlan linked) child ∧ ScanState linked s input rows child ∧
      child.mem = u.mem ∧ HashCall.At linked s .signedContent (signedSize input.bytes rows) child := by
  have r := h.state.reading
  have run := ready948 r.image h.pc
  obtain ⟨next, mem, src, len, dst, mode⟩ := values948 linked u
  have path : Follows linked u (plan948 linked) (Block.at948.out linked u) := by
    apply run.follows rfl
    rw [trace948, h.pc]; simp [plan948, BitVec.add_assoc]
  have rd := r.next run (r.cursor.at948 linked) mem
  have atCall : (Block.at948.out linked u).pc = callPC linked 966 := by
    rw [next, h.pc, BitVec.add_assoc]; rfl
  have total : u.reg 10#5 - (u.reg 18#5 + 72#64) = BitVec.ofNat 64 (signedSize input.bytes rows) := by
    rw [r.cursor.scratch, h.ptr, scratchPtr, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_comm (s.reg 11 + BitVec.ofNat 64 72), BitVec.add_sub_cancel]
  obtain ⟨dest, link, keep, same⟩ := call_state linked 966 (Block.at948.out linked u)
  have state := h.state.same (rd.call 966) (same.trans mem)
  exact ⟨path.thenPath (call_run rd.image (by decide) atCall).1, state, same.trans mem,
    (signed_bound small).trans (by decide), dest, link, state.reading.cursor.stack,
    (keep 10 (by decide)).trans (src.trans (by rw [r.cursor.scratch]; rfl)),
    (keep 11 (by decide)).trans (len.trans total),
    (keep 12 (by decide)).trans (dst.trans (by rw [r.cursor.scratch]; rfl)),
    (keep 13 (by decide)).trans mode⟩

theorem Signed.preimage (h : Signed linked s t u input rows record) (small : input.bytes.size ≤ 300) :
    EthLib.Serialization.Rlp.encode record.content =
      .ok (Discv5.Hash.RISCV64.hashMessage (digestEntry linked u)).bytes := by
  obtain ⟨data, encoded, bytes⟩ := h.content
  obtain ⟨_, _, mem, a⟩ := h.enter small
  rw [encoded, a.preimage (data := data) (by rw [mem]; exact bytes)]

end Discv5.ENRDecode.RISCV64
