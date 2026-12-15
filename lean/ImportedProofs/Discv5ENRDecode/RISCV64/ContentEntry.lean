import ImportedProofs.Discv5ENRDecode.RISCV64.ContentBytes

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

structure HeaderArgs (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (u : CPU) : Prop where
  pc : u.pc = headerAddress linked
  link : u.reg 1 = resumePC linked 934
  pointer : u.reg 10 = scratchPtr s 72
  len : u.reg 11 = BitVec.ofNat 64 (contentSize input.bytes rows)
  base : u.reg 12 = 192#64
  first : u.reg 23 = BitVec.ofNat 64 (contentStart rows)
  count : u.reg 24 = BitVec.ofNat 64 (contentSize input.bytes rows)

def headerEntry (linked : LinkedImage) (u : CPU) := callState linked 934 (Block.at898.out linked u)

theorem ScanState.header_entry (st : ScanState linked s input rows u)
    (pc : u.pc = linkedAddress linked + 898#64) (row : signatureRow s u.mem = rowBase s 1)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) :
    let child := headerEntry linked u
    Follows linked u (plan898 linked s +++ jalPlan linked 934) child ∧
      ScanState linked s input rows child ∧ child.mem = u.mem ∧ HeaderArgs linked s input rows child := by
  have r := st.reading
  have hit := shape.2.1.1
  have root : 0 < rows.size := by omega
  unfold signatureRow at row
  have run := ready898 r.image pc
    (by rw [r.cursor.stack]; exact st.locals 120 (by decide) (by decide))
    (by rw [r.cursor.stack, row]; exact r.data.field hit 8 (by decide) (by decide))
    (by rw [r.cursor.first]; exact r.data.field root 8 (by decide) (by decide))
    (by rw [r.cursor.first]; exact r.data.field root 16 (by decide) (by decide))
  obtain ⟨next, mem, _, _, ptr, len, tag, off, count, _⟩ := values898 linked u
  have path : Follows linked u (plan898 linked s) (Block.at898.out linked u) := by
    apply run.follows rfl
    rw [trace898, pc, r.cursor.stack, row, r.cursor.first]; simp [plan898, BitVec.add_assoc]
  have rd := r.next run (r.cursor.at898 linked) mem
  have atCall : (Block.at898.out linked u).pc = callPC linked 934 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have first : u.mem.read64 (u.mem.read64 (u.reg 2#5 + 120#64) + 8#64) + 64#64 =
      BitVec.ofNat 64 (contentStart rows) := by
    rw [r.cursor.stack, row, r.data.offset hit, contentStart, BitVec.ofNat_add]; rfl
  have sizeEq : (u.mem.read64 (u.reg 21#5 + 8#64) + u.mem.read64 (u.reg 21#5 + 16#64)) -
      BitVec.ofNat 64 (contentStart rows) = BitVec.ofNat 64 (contentSize input.bytes rows) := by
    rw [r.cursor.first, r.data.offset root, r.data.length root, ← BitVec.ofNat_add, decodedRootExtent parsed]
    have extent : contentSize input.bytes rows + contentStart rows = input.bytes.size :=
      Nat.sub_add_cancel (content_fits parsed shape)
    rw [← congrArg (BitVec.ofNat 64) extent, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [first, sizeEq] at len count
  obtain ⟨dest, link, k, same⟩ := call_state linked 934 (Block.at898.out linked u)
  exact ⟨path.thenPath (call_run rd.image (by decide) atCall).1, (st.same rd mem).same (rd.call _) same,
    same.trans mem, dest, link, (k 10 (by decide)).trans (ptr.trans (by rw [r.cursor.scratch]; rfl)),
    (k 11 (by decide)).trans len, (k 12 (by decide)).trans tag, (k 23 (by decide)).trans (off.trans first),
    (k 24 (by decide)).trans count⟩

end Discv5.ENRDecode.RISCV64
