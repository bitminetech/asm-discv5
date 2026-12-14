import ImportedProofs.Discv5ENRDecode.X86HashBytes
import ImportedProofs.Discv5ENRDecode.X86NodeSetup
import ImportedProofs.Discv5ENRDecode.X86Stable

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.Hash.X86_64 (wrapperBytes shaBytes keccakBytes originalInput writableStack digestOutput callerLink)
variable {sha keccak ptr dst : Val} {sw kw : UInt32} {n : Nat} {child : Authority} {trace : List Event}

def nodeScope (p sha keccak : Val) (s : Cpu) :=
  hashScope p sha keccak (callSlot s) (pointPtr s) (outputBase s) 64

structure NodeSeparation (p sha keccak : Val) (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  locals : Outside (nodeScope p sha keccak s) (localBase s) 56
  saved : Outside (nodeScope p sha keccak s) (savedBase s) 56
  table : Outside (nodeScope p sha keccak s) (itemsPtr s) 9624
  data : Outside (nodeScope p sha keccak s) (dataBase s off) wire.size
  tail : Outside (nodeScope p sha keccak s) (compressedPtr s) 3176

theorem HashCall.node_frame
    (c : HashCall base layout a .nodeId sha keccak sw kw s t u (pointPtr s) (outputBase s) 64 trace)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (safe : NodeSeparation (hashBase base) sha keccak s off wire) :
    ScanState s u a off wire rows ∧ Unchanged t.mem u.mem (compressedPtr s) 3176 := by
  have link := Edge.nodeId.field_frame r.regs ctx.mapping ctx.input
  have tail := c.run.unchanged c.boundary safe.tail
  have seq := tail.word (j := 40) (by decide)
  rw [compressedPtr, BitVec.add_assoc] at seq
  have frame : FieldFrame s off wire (Edge.nodeId.enter layout base t).mem u.mem :=
    ⟨⟨c.run.unchanged c.boundary safe.locals, c.run.unchanged c.boundary safe.saved,
      c.run.unchanged c.boundary safe.table⟩, c.run.unchanged c.boundary safe.data, seq⟩
  obtain ⟨after, table, data, _⟩ := c.run.after c.boundary
    ⟨r.regs.input, r.regs.scratch, r.regs.output⟩
  have keep := Edge.nodeId.output r.regs ctx.mapping.toClearRights
  exact ⟨(link.trans frame).scan r after table data,
    (keep.subrange (by decide : 32 + 3176 ≤ 3208)).trans tail⟩

theorem point_payload {key : ByteArray} {events : List Event} {bytes : List UInt8}
    (c : PointCall base layout a child s t u key events) (success : decompressKey key.data.toList = some bytes) :
    readOctets u.mem (pointPtr s) 64 = bytes := by
  have val := c.result.2.2 bytes success
  rw [Discv5.Imported.Secp256k1Decompress.X86_64.outputAt,
    Discv5.Imported.Secp256k1Decompress.X86_64.output, c.boundary.output] at val
  exact (point_octets _ _).symm.trans val

theorem HashBoundary.point_bytes (r : ParseRegisters s t) (ctx : ScanContext base layout a s extent off wire)
    (pl : HashPlacement p sha keccak (callSlot s) (pointPtr s) (outputBase s) 64 a)
    (apart : (pointLink s).Disjoint (pointOutput s)) :
    readOctets (Edge.nodeId.enter layout base t).mem (pointPtr s) 64 = readOctets t.mem (pointPtr s) 64 := by
  have same : Unchanged t.mem (Edge.nodeId.enter layout base t).mem (pointPtr s) 64 :=
    Edge.nodeId.unchanged r ctx.mapping.toClearRights fun i hi h =>
      apart _ ⟨h, Crypto.ARM64.Imported.caller_region_contains_offset _ pl.source i hi⟩
  exact congrArg (List.map UInt8.ofBitVec) same.bytes

end Discv5.ENRDecode.X86_64
