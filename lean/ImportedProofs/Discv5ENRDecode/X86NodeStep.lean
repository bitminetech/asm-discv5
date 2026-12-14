import ImportedProofs.Discv5ENRDecode.X86PointStep

import ImportedProofs.Discv5ENRDecode.X86TraceAuth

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

open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

structure NodeContext (base sha keccak : Val) (sw kw : UInt32) (a : Authority)
    (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  mapping : HashMapping (hashBase base) sha keccak sw kw a
  placement : HashPlacement (hashBase base) sha keccak (callSlot s) (pointPtr s) (outputBase s) 64 a
  safe : NodeSeparation (hashBase base) sha keccak s off wire

structure NodeStep (base : Val) (layout : LinkLayout) (sha keccak : Val) (sw kw : UInt32)
    (a : Authority) (s t u : Cpu) (trace : List Event) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at968.ops t) (nodeSetup t)
  call : HashCall base layout a .nodeId sha keccak sw kw s (nodeSetup t) u (pointPtr s) (outputBase s) 64 trace
  front : parentTrace Block.at968.ops t = blockEvents base .at968 {}
  edge : edgeTrace .nodeId layout (nodeSetup t) = callEvents base (localBase s) layout .nodeId

theorem ScanState.node (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 968#64) (h : NodeContext base sha keccak sw kw a s off wire)
    (resident : HashResident (hashBase base) sha keccak sw kw t)
    (apart : (pointLink s).Disjoint (pointOutput s)) (point : readOctets t.mem (pointPtr s) 64 = bytes) :
    ∃ u trace, NodeStep base layout sha keccak sw kw a s t u trace ∧
      Stable a t u ∧ ScanState s u a off wire rows ∧ u.rip = base + 994#64 ∧
      Unchanged t.mem u.mem (compressedPtr s) 3176 ∧
      memoryBytes32 (byteView u.mem) (outputBase s) = (keccak256 ⟨bytes.toArray⟩).map UInt8.toBitVec := by
  obtain ⟨setup, state, here, b⟩ := r.node_setup ctx img pc
  have same : Stable a t (nodeSetup t) := setup.keeps_unwritable
  obtain ⟨u, trace, call⟩ := b.call state.regs ctx (same.scan ctx img) here h.mapping
    h.placement (same.hash h.mapping resident) (by decide) (.inl rfl)
  obtain ⟨after, tail⟩ := call.node_frame state ctx h.safe
  refine ⟨u, trace, ⟨setup, call, trace968 r.regs.live rfl pc, edge_events state.regs here⟩, same.trans call.stable, after, call.pc, tail, ?_⟩
  apply call.run.keccak_result b
  rw [HashBoundary.point_bytes state.regs ctx h.placement apart]
  change readOctets t.mem (pointPtr s) 64 = bytes.toArray.toList
  rw [point, List.toList_toArray]

end Discv5.ENRDecode.X86_64
