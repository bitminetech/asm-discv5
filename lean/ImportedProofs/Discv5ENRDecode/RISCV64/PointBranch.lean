import ImportedProofs.Discv5ENRDecode.RISCV64.PointFrame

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

open EthLib.Networking.Enr (Enr)
open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (Result)
variable {wire key : ByteArray} {record : Enr} {capacity : Nat}

theorem RequiredRecord.invalid_point (r : RequiredRecord wire rows record key)
    (enough : 10240 ≤ capacity) (bad : decompressKey key.data.toList = none) :
    reference capacity wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), r.decoded]
  change (match checkV4 record with
    | none => Outcome.invalidRecord | some value => Outcome.checked value) = .invalidRecord
  suffices rejected : checkV4 record = none by rw [rejected]
  unfold checkV4 checkV4Using
  split
  · rfl
  · simp only [r.identity, ne_eq, not_true_eq_false, if_false, r.publicKey, r.length, bind, Option.bind]
    rw [bad]



def pointExit (linked : LinkedImage) (s : CPU) := Block.at858.out linked s

theorem Point.Arguments.branch (args : Point.Arguments linked s u) (res : Result u v)
    (required : RequiredRecord input.bytes rows record key)
    (found : publishedKey s u.mem = key.data.toList) (state : ScanState linked s input rows v)
    (enough : 10240 ≤ size) :
    let t := pointExit linked v
    Follows linked v (plan858 linked) t ∧ ScanState linked s input rows t ∧ t.mem = v.mem ∧
      ((decompressKey key.data.toList = none ∧ reference size input.bytes = .invalidRecord ∧ t.pc = linkedAddress linked + 1004#64) ∨
      (t.pc = linkedAddress linked + 860#64 ∧
        ∃ bytes, decompressKey key.data.toList = some bytes ∧
          octets t.mem (s.reg 11 + 376#64) 64 = bytes)) := by
  have pc : v.pc = linkedAddress linked + 858#64 := by
    rw [res.pc, args.link, resumePC, callPC, BitVec.add_assoc]; rfl
  have run := ready858 state.reading.image pc
  obtain ⟨next, mem⟩ := values858 linked v
  obtain ⟨status, data⟩ := args.result_bytes res found
  have after := state.reading.next run (state.reading.cursor.at858 linked) mem
  refine ⟨run.follows rfl ?_, state.same after mem, mem, ?_⟩
  · rw [trace858, pc]; rfl
  · cases result : decompressKey key.data.toList with
    | none =>
      refine .inl ⟨rfl, required.invalid_point enough result, ?_⟩
      rw [result] at status
      change v.reg 10#5 = 5#64 at status
      rw [pointExit, next, status, pc, if_pos (by decide), BitVec.add_assoc]
      rfl
    | some bytes =>
      refine .inr ⟨?_, bytes, rfl, ?_⟩
      · rw [result] at status
        change v.reg 10#5 = 0#64 at status
        rw [pointExit, next, status, pc, if_neg (by decide), BitVec.add_assoc]
        rfl
      · rw [pointExit, mem]; exact data bytes result

theorem ScanState.point_hash (h : ScanState linked s input rows u)
    (pc : u.pc = linkedAddress linked + 860#64) :
    let child := callState linked 872 (Block.at860.out linked u)
    Follows linked u (plan860 linked +++ jalPlan linked 872) child ∧
      ScanState linked s input rows child ∧ child.mem = u.mem ∧
      child.pc = hashAddress linked ∧ child.reg 1 = resumePC linked 872 ∧
      child.reg 10 = s.reg 11 + 376#64 ∧ child.reg 11 = 64#64 ∧
      child.reg 12 = s.reg 12 ∧ child.reg 13 = 1#64 := by
  have run := ready860 h.reading.image pc
  obtain ⟨next, mem, src, len, dst, mode⟩ := values860 linked u
  have path : Follows linked u (plan860 linked) (Block.at860.out linked u) := by
    apply run.follows rfl
    rw [trace860, pc]; simp [plan860, BitVec.add_assoc]
  have rd := h.reading.next run (h.reading.cursor.at860 linked) mem
  have atCall : (Block.at860.out linked u).pc = callPC linked 872 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  obtain ⟨dest, link, keep, same⟩ := call_state linked 872 (Block.at860.out linked u)
  exact ⟨path.thenPath (call_run rd.image (by decide) atCall).1, h.same (rd.call _) (same.trans mem),
    same.trans mem, dest, link, (keep 10 (by decide)).trans (src.trans (by rw [h.reading.cursor.scratch])),
    (keep 11 (by decide)).trans len, (keep 12 (by decide)).trans (dst.trans h.reading.cursor.output),
    (keep 13 (by decide)).trans mode⟩

end Discv5.ENRDecode.RISCV64
