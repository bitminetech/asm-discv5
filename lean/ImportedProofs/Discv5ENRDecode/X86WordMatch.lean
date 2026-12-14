import ImportedProofs.Discv5ENRDecode.X86WireWord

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

theorem packed_iff {xs ys : List UInt8} {w : Nat}
    (len : xs.length = ys.length) (bound : xs.length ≤ 8) (width : 8 * xs.length ≤ w) :
    (packed xs).setWidth w = (packed ys).setWidth w ↔ xs = ys := by
  constructor
  · intro heq
    apply packed_inj len bound
    intro i hi
    have test := congrArg (fun b : BitVec w => b.getLsbD i) heq
    simpa [show i < w by omega] using test
  · rintro rfl; rfl

theorem matches_dword (v : Val) (j : Nat) :
    matchesName .d v j = true ↔ v.setWidth 32 = (nameWord j .d).setWidth 32 := by
  simp only [matchesName, Value.isZero, Flags.subResult, beq_iff_eq, Value.trunc]
  have low (x : Val) : x &&& Size.d.mask = (x.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (x &&& BitVec.ofNat 64 (2^32-1)).getLsbD i = _
    rw [show BitVec.ofNat 64 (2^32 - 1) = (BitVec.allOnes 32).setWidth 64 from rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
      decide_true, Bool.true_and, Bool.and_comm]
  simp only [low]
  bv_omega

theorem matches_qword (v : Val) (j : Nat) :
    matchesName .q v j = true ↔ v = nameWord j .q := by
  simp only [matchesName, Value.isZero, Flags.subResult, beq_iff_eq, Value.trunc_q]
  bv_omega

end Discv5.ENRDecode.X86_64
