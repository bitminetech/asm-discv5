import ImportedProofs.Secp256k1ECDH.ARM64.Scalar
import ImportedProofs.Secp256k1PointAdd.ARM64.Geometry

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.P256.PointLoad (read_be_limbs_on read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1PointAdd.ARM64 (read_block)
open Secp256k1Decompress.ARM64 (serial_readable)

set_option maxHeartbeats 2000000
attribute [local irreducible] liftState

theorem PeerReady.outside {s u : State} (r : PeerReady s u) (h : Entry s)
    (p : Word) (away : ¬ (Secp256k1ECDH.ARM64.stack s).Contains p) : u.mem.cells p = s.mem.cells p := by
  have apart : ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p := by
    intro hit
    apply away
    rcases h.liftScope p hit with left | right
    · exact regionSlice_inside _ _ _ h.stackGrant.toReadable.valid (by change 480 + 448 ≤ 1312; decide) p left
    · exact regionSlice_inside _ _ _ h.stackGrant.toReadable.valid (by change 960 + 96 ≤ 1312; decide) p right
  rw [r.frame p apart]
  change (Crypto.HMACSHA256.ARM64.frameMem s 96).cells p = _
  rw [← h.liftRegisters.memory]
  exact h.liftMemoryOutsideStack p away

theorem PeerReady.key {s u : State} (r : PeerReady s u) (h : Entry s) :
    digestWords u.mem (u.readReg64 .x19) = digestWords s.mem (s.readReg64 .x1) := by
  have same p (hit : (secret s).Contains p) := r.outside h p (fun scratch => h.stackSecret p ⟨scratch, hit⟩)
  rw [r.scalar]
  simpa only [secret, BitVec.add_zero] using read_be_limbs_on h.secretGrant.valid same 0 (by decide : 0 + 32 ≤ 32)

theorem Entry.scalarMemory {s u : State} {events : List InstructionObservation} (h : Entry s)
    (r : PeerReady s u) (path : LinkedExecution (images s.pc) s events u)
    (order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs) :
    ScalarMemory s.pc u := by
  have same p (hit : (linked s).Contains p) := r.outside h p (fun scratch => h.stackCode p ⟨scratch, hit⟩)
  have fit : orderOffset + 32 ≤ (linked s).bytes := by change orderOffset + 32 ≤ 0x1ac8; decide
  have scalarRead := read_block h.secretGrant.valid
    (m := u.mem) (fun p hit => serial_readable path p 1 (h.secretGrant.bytes p hit)) 0 (by change 0 + 32 ≤ 32; decide)
  have tableRead := read_block h.imageGrant.valid
    (m := u.mem) (fun p hit => serial_readable path p 1 (h.imageGrant.bytes p hit)) orderOffset fit
  refine ⟨?_, tableRead, (read_limbs_on h.imageGrant.valid same _ fit).trans order⟩
  rw [r.scalar]
  simpa only [secret, BitVec.add_zero] using scalarRead

end Discv5.Imported.Secp256k1ECDH.ARM64
