import ImportedProofs.Discv5ENRDecode.X86VerifyInput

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

open Discv5.IDVerify.X86_64 (VerifierResident verifierRegion verifier_resident_after_frame
  native_input hash_digest_octets)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}
open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

open Discv5.Imported.Secp256k1Verify (inputOfBytes)
variable {data : ByteArray}

structure VerifyContext (base : Val) (layout : LinkLayout) (a child : Authority)
    (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  placement : VerifyPlacement (verifyBase base layout) s child
  code : VerifyMapping (verifyBase base layout) a
  external : ¬(verifierRegion (verifyBase base layout)).Contains (base + 1139#64)
  safe : PreservesScan (verifyScope (verifyBase base layout) s) s off wire
  write : ∀ q, (verifyScope (verifyBase base layout) s).exclusive q → a.writable q
  read : DataPermitted a ⟨false, verdictPtr s, 8⟩

structure VerifyStep (base : Val) (layout : LinkLayout) (a child : Authority)
    (s t u : Cpu) (trace : List Event) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at1111.ops t) (verifySetup t)
  call : LinkedReplay (family base layout) a (verifySetup t) (edgeTrace .verify layout (verifySetup t))
    (verifyChild base layout t)
  boundary : VerifyBoundary (verifyBase base layout) (base + 1139#64) s (verifyChild base layout t)
  run : VerifyRun (verifyBase base layout) child (verifyChild base layout t) u trace
  front : parentTrace Block.at1111.ops t = blockEvents base .at1111 {}
  edge : edgeTrace .verify layout (verifySetup t) = callEvents base (localBase s) layout .verify

theorem ScanState.verify_call (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1111#64)
    (h : VerifyContext base layout a child s off wire)
    (image : VerifierResident (verifyBase base layout) t.mem) :
    ∃ u trace, VerifyStep base layout a child s t u trace := by
  obtain ⟨setup, state, here⟩ := r.verify_setup ctx img pc
  have current := (img.after ctx (.parent (limit := 16) ⟨setup, by count_steps⟩)).parent
  have call := Edge.verify.replay here state.regs.live current ctx.mapping.code (by
    rw [state.regs.push]
    rintro _ ⟨i, hi, rfl⟩
    have grant := ctx.mapping.linkGranted _ (Discv5.Bucket.X86_64.offset_in ctx.mapping.linkValid hi)
    exact ⟨grant.2.2, grant.2.1⟩) (by
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ h.code.read.extent 0
      (by decide : 0 < 0x1998)
    have first := (h.code.read.read _ hit).1
    simpa [verifierRegion, verifyBase, Edge.destinationOffset] using first)
  have b := verify_arguments (base := base) (layout := layout) r.regs
  have target := (ctx.mapping.code.code 1139 (by rw [size_eq]; decide)).1
  have aligned : (callSlot s).toNat % 16 = 8 := by
    rw [callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, ctx.mapping.alignment]
    decide
  have same : Stable a t (verifyChild base layout t) := (setup.append call).keeps_unwritable
  obtain ⟨u, trace, run⟩ := b.invoke h.placement (same.verifier h.code image) aligned target h.external
  exact ⟨u, trace, setup, call, b, run, trace1111 r.regs.live rfl pc, edge_events state.regs here⟩

end Discv5.ENRDecode.X86_64
