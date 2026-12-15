import ImportedProofs.Discv5ENRDecode.RISCV64.AuthState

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

open Crypto.RISCV64.Linked (Replay)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (images Result stack)

theorem Buffers.child_valid (b : Buffers s input size) : (childSpace s).Valid :=
  regionSlice_valid _ 0 1936 b.stack.valid (by change _ ≤ 2064; decide)

theorem Buffers.auth_valid (b : Buffers s input size) (enough : 10240 ≤ size) : (authSpace s).Valid := by
  have valid : (s.reg 11).toNat + size ≤ 2^64 := b.scratch.valid
  change (s.reg 11).toNat + 480 ≤ 2^64
  omega

theorem Point.Path.auth (path : Point.Path u groups v) (args : Point.Arguments linked s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) : AuthFrame s u v := by
  intro a child scratch _
  apply path.frame
  · have area : stack u = regionSlice (childSpace s) 1152 784 := by
      rw [args.stack_eq]
      simp [childSpace, regionSlice]
    rw [area]
    exact fun hit => child (regionSlice_inside _ 1152 784 b.child_valid (by change _ ≤ 1936; decide) a hit)
  · rw [Discv5.Imported.Secp256k1Decompress.RISCV64.destination, args.result]
    exact fun hit => scratch (regionSlice_inside _ 376 64 (b.auth_valid enough) (by change _ ≤ 480; decide) a hit)

theorem point_reads {base : Addr} (path : Replay (images base) u groups v) : KeepsReads u v := by
  induction path with
  | nil => exact fun _ h => h
  | @step before after r op rest fetched permit later ih =>
    intro p prior
    apply ih
    cases op with
    | core x => exact x.keeps_read before p 1 prior
    | shiftRight => exact prior

theorem point_cursor (result : Result u v) (cur : Cursor s u input rows) : Cursor s v input rows := by
  apply cur.keep
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result.sp
  · exact result.registers ⟨2, by decide⟩
  · exact result.registers ⟨3, by decide⟩
  · exact result.registers ⟨4, by decide⟩
  · exact result.registers ⟨5, by decide⟩
  · exact result.registers ⟨6, by decide⟩
  · exact result.registers ⟨7, by decide⟩

theorem Point.Path.restore (path : Point.Path u groups v) (args : Point.Arguments linked s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (state : ScanState linked s input rows u)
    (entry : Resident linked s) (perm : SamePermission s v) (result : Result u v) :
    ScanState linked s input rows v :=
  (path.auth args b enough).restore b enough state entry perm (point_reads path.replay)
    (point_cursor result state.reading.cursor)

end Discv5.ENRDecode.RISCV64
