import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderReturn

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

variable {d len : Nat}

def ScratchWrite (s u v : CPU) (d len : Nat) : Prop :=
  ∀ x, ¬(Region.mk (scratchPtr s d) len).Contains x → v.mem.cells x = u.mem.cells x

theorem ScratchWrite.earlier (h : ScratchWrite s u v d len) (b : Buffers s input size)
    (enough : 10240 ≤ size) (fit : d + len ≤ 480) (early : j + n ≤ d) :
    octets v.mem (scratchPtr s j) n = octets u.mem (scratchPtr s j) n := by
  apply List.map_congr_left
  intro i hi
  have hit := caller_region_contains_offset _ (regionSlice_valid _ j n b.scratch.valid
    (by change _ ≤ size; omega)) i (List.mem_range.mp hi)
  have sep := regionSlices_disjoint _ j n d len b.scratch.valid early (by change _ ≤ size; omega)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h _ (fun bad => sep _ ⟨hit, bad⟩)))

theorem ScratchWrite.id (h : ScratchWrite s u v d len) (b : Buffers s input size)
    (enough : 10240 ≤ size) (fit : d + len ≤ 480) :
    octets v.mem (s.reg 12) 32 = octets u.mem (s.reg 12) 32 := by
  apply List.map_congr_left
  intro i hi
  have inside := caller_region_contains_offset _ b.output.valid i
    (show i < 3208 from (List.mem_range.mp hi).trans_le (by decide))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h _ (fun hit =>
    b.scratchOutput _ ⟨b.work_inside enough fit _ hit, inside⟩)))

theorem ScratchWrite.frame (h : ScratchWrite s u v d len) (b : Buffers s input size)
    (enough : 10240 ≤ size) (fit : d + len ≤ 480) : AuthFrame s u v :=
  fun x _ away _ => h x (fun hit => away
    (regionSlice_inside _ d len (b.auth_valid enough) fit x hit))

structure AfterHeader (linked : LinkedImage) (s v : CPU) (input : ByteList) (rows : Array Record) : Prop where
  state : ScanState linked s input rows v
  pc : v.pc = linkedAddress linked + 938#64
  ptr : v.reg 10#5 = scratchPtr s (suffixSlot input.bytes rows)
  first : v.reg 23#5 = BitVec.ofNat 64 (contentStart rows)
  count : v.reg 24#5 = BitVec.ofNat 64 (contentSize input.bytes rows)
  content : octets v.mem (scratchPtr s 72) (headerSize input.bytes rows) =
    (contentHeader input.bytes rows).map UInt8.ofBitVec

theorem HeaderCall.Effect.resume (effect : HeaderCall.Effect linked s input rows u v)
    (env : ScanHost layout ram linked start s input size placement)
    (st : ScanState linked s input rows u) (args : HeaderArgs linked s input rows u)
    (perm : SamePermission s v) :
    ScratchWrite s u v 72 2 ∧ AfterHeader linked s v input rows := by
  have h : ScratchWrite s u v 72 2 := effect.frame
  refine ⟨h, (h.frame env.buffers env.enough (by decide)).restore env.buffers env.enough st
    env.entry perm effect.reads (st.reading.cursor.keep ?_), effect.pc, effect.pointer,
    (effect.kept 23 (by decide)).trans args.first, (effect.kept 24 (by decide)).trans args.count,
    effect.content⟩
  exact fun r hr => effect.kept r ((by decide +kernel :
    ∀ r ∈ ([2,9,18,19,20,21,22] : List Reg), r ∈ HeaderCall.saved) r hr)

end Discv5.ENRDecode.RISCV64
