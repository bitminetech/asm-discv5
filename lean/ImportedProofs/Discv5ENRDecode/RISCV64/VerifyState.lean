import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyInput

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

open Crypto.RISCV64.Linked (Replay)
open Discv5.Imported.Secp256k1Verify.RISCV64 (images NativeResult scope hash signature)

structure Verifier.Host (layout : TranslatedMemory) (linked : LinkedImage) (s : CPU) (size : Nat) : Prop where
  mapped : Verifier.Mapped (verifyAddress linked) s
  text : ∀ a, (Discv5.IDVerify.RISCV64.verifierRegion (verifyAddress linked)).Contains a → layout.observed a
  output : ∀ a, (outputBuffer s).Contains a → layout.observed a
  scratch : ∀ a, (scratchBuffer s size).Contains a → layout.observed a
  stack : ∀ a, (stackBuffer s).Contains a → layout.observed a

theorem Verifier.Host.covers (host : Verifier.Host layout linked s size)
    (args : Verifier.Arguments linked s u) (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (scope u).protected a → layout.observed a := by
  rintro a ((code | key | digest | sig) | stack | dst)
  · apply host.text
    rw [← args.pc]; exact code
  · exact host.output a (args.key_in b a key)
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.hash, args.digest] at digest
    exact host.scratch a (b.work_inside enough (slotIndex := 440) (n := 32) (by decide) a digest)
  · rw [signature, args.sig] at sig
    exact host.scratch a (b.work_inside enough (slotIndex := 8) (n := 64) (by decide) a sig)
  · exact host.stack a (args.stack_in b a stack)
  · exact host.scratch a (args.dest_in b enough a dst)

theorem Verifier.Path.auth (path : Verifier.Path u groups v) (args : Verifier.Arguments linked s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) : AuthFrame s u v := by
  intro a child scratch _
  apply path.frame
  · rw [args.stack_eq]; exact child
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.destination, args.result]
    exact fun hit => scratch (regionSlice_inside _ 472 8 (b.auth_valid enough) (by change _ ≤ 480; decide) a hit)

theorem Verifier.Path.id (path : Verifier.Path u groups v) (args : Verifier.Arguments linked s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) :
    octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32 := by
  apply List.map_congr_left
  intro i hi
  have inside := caller_region_contains_offset _ b.output.valid i
    (show i < 3208 from (List.mem_range.mp hi).trans_le (by decide))
  have cell := path.frame _ (fun hit => b.outputStack _ ⟨inside, args.stack_in b _ hit⟩)
    (fun hit => b.scratchOutput _ ⟨args.dest_in b enough _ hit, inside⟩)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ cell)

theorem verify_reads {base : Addr} (path : Replay (images base) u groups v) : KeepsReads u v := by
  induction path with
  | nil => exact fun _ h => h
  | @step before after r op rest fetched permit later ih =>
    intro p prior
    apply ih
    cases op with
    | core x => exact x.keeps_read before p 1 prior
    | shiftRight => exact prior

theorem verify_cursor (result : NativeResult u v) (cur : Cursor s u input rows) : Cursor s v input rows := by
  apply cur.keep
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result.sp
  · exact result.saved ⟨2, by decide⟩
  · exact result.saved ⟨3, by decide⟩
  · exact result.saved ⟨4, by decide⟩
  · exact result.saved ⟨5, by decide⟩
  · exact result.saved ⟨6, by decide⟩
  · exact result.saved ⟨7, by decide⟩

theorem Verifier.Path.restore (path : Verifier.Path u groups v) (args : Verifier.Arguments linked s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (state : ScanState linked s input rows u)
    (entry : Resident linked s) (perm : SamePermission s v) (result : NativeResult u v) :
    ScanState linked s input rows v :=
  (path.auth args b enough).restore b enough state entry perm (verify_reads path.replay)
    (verify_cursor result state.reading.cursor)

end Discv5.ENRDecode.RISCV64
