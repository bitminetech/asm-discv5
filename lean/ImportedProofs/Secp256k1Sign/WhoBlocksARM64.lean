import ImportedProofs.Secp256k1Sign.WhoControl
import ImportedProofs.Secp256k1Sign.WhoCallARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .findRequest => 0
  | .test .found => 40
  | .test .pending => 44
  | .args .drawKey => 60
  | .args .publicKey => 88
  | .test .key => 108
  | .args .copyLocal => 112
  | .args .copyRemote => 132
  | .args .derive => 144
  | .test .derived => 180
  | .args .sign => 184
  | .test .signed => 220
  | .args .copyPoint => 224
  | .args .install => 244
  | .args .drawIV => 276
  | .args .copyId => 312
  | .args .storeCounter => 328
  | .args .drawTail => 344
  | .test .attach => 360
  | .args .copyRecord => 400
  | .args .message => 420
  | .args .encode => 432
  | .test .encoded => 492
  | .args .send => 496
  | .args .copyNonce => 508
  | .args .resend => 524
  | .exit => 556
  | .call e => site e

def block (l : LinkLayout) : Block → List Instr
  | .args .findRequest => ((instructions l).drop 0).take 9
  | .test .found => ((instructions l).drop 10).take 1
  | .test .pending => ((instructions l).drop 11).take 4
  | .args .drawKey => ((instructions l).drop 15).take 6
  | .args .publicKey => ((instructions l).drop 22).take 4
  | .test .key => ((instructions l).drop 27).take 1
  | .args .copyLocal => ((instructions l).drop 28).take 4
  | .args .copyRemote => ((instructions l).drop 33).take 2
  | .args .derive => ((instructions l).drop 36).take 8
  | .test .derived => ((instructions l).drop 45).take 1
  | .args .sign => ((instructions l).drop 46).take 8
  | .test .signed => ((instructions l).drop 55).take 1
  | .args .copyPoint => ((instructions l).drop 56).take 4
  | .args .install => ((instructions l).drop 61).take 7
  | .args .drawIV => ((instructions l).drop 69).take 8
  | .args .copyId => ((instructions l).drop 78).take 3
  | .args .storeCounter => ((instructions l).drop 82).take 3
  | .args .drawTail => ((instructions l).drop 86).take 3
  | .test .attach => ((instructions l).drop 90).take 10
  | .args .copyRecord => ((instructions l).drop 100).take 4
  | .args .message => ((instructions l).drop 105).take 2
  | .args .encode => ((instructions l).drop 108).take 14
  | .test .encoded => ((instructions l).drop 123).take 1
  | .args .send => ((instructions l).drop 124).take 2
  | .args .copyNonce => ((instructions l).drop 127).take 3
  | .args .resend => ((instructions l).drop 131).take 7
  | .exit => ((instructions l).drop 139).take 7
  | .call e => [branch l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 146 := by
  cases r with
  | packet a b => cases l <;> cases a <;> cases b <;> decide +kernel
  | _ => cases l <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + 4) rest

def located (l : LinkLayout) (b : Block) := atOffsets (offset b) (block l b)

theorem layout_exact (l : LinkLayout) :
    (order.flatMap (located l)).map Prod.fst = (List.range 146).map (4 * ·) := by
  cases l <;> decide +kernel

theorem block_decoded (l : LinkLayout) (b : Block) :
    ∀ pair ∈ located l b, decodeAt (image l) pair.1 = some pair.2 := by
  have all : (order.flatMap (located l)).all
      (fun p => decide (decodeAt (image l) p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,all_blocks b,member⟩))

end Discv5.OnWhoareyou.ARM64
