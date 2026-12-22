import ImportedProofs.Discv5ENRDecode.X86InitialOutput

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

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

variable {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}
  {sha keccak : Val} {sw kw : UInt32} {pointAuth verifyAuth : Authority}
  {z : Cpu} {capacity : Nat}

variable {p : Val}
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
theorem PointImage.transfer (img : PointImage p t) (rights : PointAuthority p a)
    (path : Stable a t u) : PointImage p u := by
  have fit := rights.read.extent
  have same (q : Val) (inside : (pointRegion p).Contains q) :=
    path q (rights.fixed q inside)
  have limbs (j : Nat) (inside : j + 32 ≤ 0x2498) :
      readLimbs u.mem (p + BitVec.ofNat 64 j) = readLimbs t.mem (p + BitVec.ofNat 64 j) := by
    apply read_limbs_of_agreement t.mem u.mem (regionSlice (pointRegion p) j 32)
      (regionSlice_valid _ _ _ fit inside) (by change 32 ≤ 32; decide)
    exact fun q hit => same q (regionSlice_inside _ _ _ fit inside q hit)
  have word := read_word_of_agreement t.mem u.mem (pointRegion p) fit same 0x2328 (by decide : 0x2328 + 8 ≤ 0x2498)
  exact ⟨fun r => path.code (rights.execute r) (img.code r),
    (congrArg _ (limbs 0x2308 (by decide))).trans img.modulus, (congrArg BitVec.toNat word).trans img.inverse,
    (congrArg _ (limbs 0x2330 (by decide))).trans img.one,
    (congrArg _ (limbs 0x2350 (by decide))).trans img.r2,
    (congrArg _ (limbs 0x2438 (by decide))).trans img.seven,
    (congrArg _ (limbs 0x2478 (by decide))).trans img.squareExponent,
    (congrArg _ (limbs 0x2458 (by decide))).trans img.inverseExponent⟩



theorem Stable.images (stable : Stable a t u)
    (ctx : ScanContext base layout a s extent off wire)
    (h : AuthContext base layout a pointAuth verifyAuth sha keccak sw kw s off wire)
    (img : AuthImages base layout sha keccak sw kw s verifyAuth t) :
    AuthImages base layout sha keccak sw kw s verifyAuth u :=
  ⟨stable.scan ctx img.caller, img.point.transfer h.point.code stable, stable.hash h.node.mapping img.hash,
    stable.code (h.header.authority ctx.mapping.toClearRights) img.header, stable.verifier h.verify.code img.verify⟩

theorem Cleared.stable (run : Cleared base layout a s t events) (h : ClearRights base layout a s) :
    Stable a s t := by
  intro q fixed
  rw [run.outside _ (fun hit => fixed (h.outputGranted _ hit).1)]
  exact run.replay.keeps_unwritable q fixed

theorem Parsed.stable (p : Parsed base layout a s t u extent off wire len trace)
    (write : ∀ q, (parsePlace base layout s).stack.Contains q ∨ (tableRegion s).Contains q → a.writable q) :
    Stable a t u := by
  intro q fixed
  rw [p.frame_byte q (fun hit => fixed (write _ (.inl hit))) (fun hit => fixed (write _ (.inr hit)))]
  exact p.replay.keeps_unwritable q fixed

end Discv5.ENRDecode.X86_64
