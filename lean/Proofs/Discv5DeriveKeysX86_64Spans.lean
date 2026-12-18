import Proofs.Discv5DeriveKeysX86_64Placement

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.HMACSHA256.X86_64 (shaAddress localBodies)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt bounds decode_inside)
open private Discv5.Imported.Secp256k1ECDH.X86_64.checked_fetch
  Discv5.Imported.Secp256k1ECDH.X86_64.routineOffset from Proofs.Discv5DeriveKeysX86_64Unique
open private ExpandTrace.hmac_interval ExpandTrace.routineEnd ExpandTrace.sha_fetch_inside
  from Proofs.Discv5DeriveKeysX86_64ExpandPublic

private theorem fetch_limit {i : Instr} {d : Array UInt8 → Option Instr}
    {b : List (Array UInt8)} {p : Val} (f : fetch d b p t = some i)
    (positive : b.all (fun chunk => decide (0 < chunk.size)) = true) :
    (t.rip - p).toNat < byteLength b := by
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt d b (t.rip - p).toNat
    d (Crypto.Keccak256.fetchBytes (fun address => UInt8.ofBitVec (t.mem.read address)) t.rip expected.len)) =
      some i at f
  obtain ⟨_, decoded, _⟩ := Option.bind_eq_some_iff.mp f
  exact decode_inside positive decoded

theorem outer_span {i : Instr}
    (f : fetch decodeChunk (chunks layout) s.rip t = some i) :
    Site.outer.contains layout s t.rip := by
  have positive : (chunks layout).all (fun chunk => decide (0 < chunk.size)) = true := by
    cases layout <;> decide +kernel
  have length : byteLength (chunks layout) = extent := by cases layout <;> decide +kernel
  refine ⟨.outer, rfl, ?_⟩
  simpa only [Segment.contains, Segment.offset, Segment.size, BitVec.add_zero, BitVec.ofNat_eq_ofNat, length]
    using fetch_limit f positive

theorem key_span {i : Instr} {r : Discv5.Imported.Secp256k1ECDH.X86_64.Image}
    (known : loaded ((familyAt (ecdhBase layout s)).bytes r) ((familyAt (ecdhBase layout s)).address r) t)
    (f : fetch ((familyAt (ecdhBase layout s)).decoder r) ((familyAt (ecdhBase layout s)).bytes r)
      ((familyAt (ecdhBase layout s)).address r) t = some i) :
    Site.key.contains layout s t.rip := by
  obtain ⟨off, eq, inside, _⟩ := Discv5.Imported.Secp256k1ECDH.X86_64.checked_fetch known f
  refine ⟨.key, rfl, ?_⟩
  have limit : Discv5.Imported.Secp256k1ECDH.X86_64.routineOffset r + byteLength ((familyAt 0#64).bytes r) ≤ 0x23b8 := bounds r
  change (t.rip - ecdhBase layout s).toNat < 0x23b8
  omega

theorem hash_span {e : Event}
    (step : ExpandTrace.Flat (hmacBase layout s) a t e u) :
    Site.hash.contains layout s t.rip := by
  cases step with
  | body op =>
    cases op with
    | @localStep r _ _ _ kind found _ _ _ _ _ =>
      refine ⟨.mac, rfl, ?_⟩
      have extent : ExpandTrace.routineEnd r ≤ 1057 := by
        simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at kind
        rcases kind with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      exact Nat.lt_of_lt_of_le (ExpandTrace.hmac_interval kind found).2 extent
  | sha found _ _ =>
    refine ⟨.sha, rfl, ?_⟩
    have bound := ExpandTrace.sha_fetch_inside found
    rw [shaAddress, hmacBase, BitVec.add_assoc] at bound
    exact bound

theorem copy_span {i : Instr} (layout : LinkLayout)
    (f : Discv5.Copy.X86_64.fetch (copyBase s) t = some i) :
    Site.copy.contains layout s t.rip := by
  refine ⟨.copy, rfl, ?_⟩
  dsimp only [Discv5.Copy.X86_64.fetch] at f
  split at f
  · rename_i inText
    change (t.rip - copyBase s).toNat ∈ [0, 3, 5, 8] at inText
    change (t.rip - copyBase s).toNat < 9
    simp only [List.mem_cons, List.not_mem_nil] at inText
    rcases inText with h | h | h | h | h <;> simp_all only <;> decide
  · contradiction

end Discv5.DeriveKeys.X86_64
