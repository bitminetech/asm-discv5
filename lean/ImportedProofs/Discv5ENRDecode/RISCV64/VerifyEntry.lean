import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyGrant
import ImportedProofs.Discv5ENRDecode.RISCV64.DigestRun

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

def verifyEntry (linked : LinkedImage) (u : CPU) := callState linked 986 (Block.at970.out linked u)

def verifyPlan (linked : LinkedImage) := plan970 linked +++ jalPlan linked 986

theorem Digested.enter (h : Digested linked s t u input rows record) :
    let child := verifyEntry linked u
    Follows linked u (verifyPlan linked) child ∧ ScanState linked s input rows child ∧
      child.mem = u.mem ∧ Verifier.Arguments linked s child := by
  have r := h.state.reading
  have run := ready970 r.image h.pc
  obtain ⟨next, mem, src, digest, sig, dst⟩ := values970 linked u
  have path : Follows linked u (plan970 linked) (Block.at970.out linked u) := by
    apply run.follows rfl
    rw [trace970, h.pc]; simp [plan970, BitVec.add_assoc]
  have rd := r.next run (r.cursor.at970 linked) mem
  have atCall : (Block.at970.out linked u).pc = callPC linked 986 := by
    rw [next, h.pc, BitVec.add_assoc]; rfl
  obtain ⟨dest, link, keep, same⟩ := call_state linked 986 (Block.at970.out linked u)
  have state := h.state.same (rd.call 986) (same.trans mem)
  exact ⟨path.thenPath (call_run rd.image (by decide) atCall).1, state, same.trans mem,
    dest, link, state.reading.cursor.stack,
    (keep 10 (by decide)).trans (src.trans (by rw [r.cursor.output]; rfl)),
    (keep 11 (by decide)).trans (digest.trans (by rw [r.cursor.scratch]; rfl)),
    (keep 12 (by decide)).trans (sig.trans (by rw [r.cursor.scratch]; rfl)),
    (keep 13 (by decide)).trans (dst.trans (by rw [r.cursor.scratch]; rfl))⟩

end Discv5.ENRDecode.RISCV64
