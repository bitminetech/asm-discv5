import EthLib.Base.Proofs.ByteOrder
import ImportedProofs.Secp256k1Sign.InitPacked
import Proofs.Secp256k1Decompress.Arithmetic
import Proofs.Secp256k1LiftX.ByteView

namespace Discv5.Init.SupplierPoint

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent rootCandidate rhs liftX ProjectivePoint)
open Discv5.Imported.Secp256k1Decompress (coordinateBytes)
open EthLib.Base.ByteOrder (toBE)

set_option maxHeartbeats 1500000
set_option maxRecDepth 17000

attribute [local irreducible] rootCandidate Fp.pow

private theorem rhs_val (x : Fp) : (LiftX.rhs x).val = rhs x.val := by
  have eq : Fp.toZMod (LiftX.rhs x) = ((x.val : ZMod Fp.modulus) ^ 3 + 7) := by
    rw [show (x.val : ZMod Fp.modulus) = Fp.toZMod x from ZMod.natCast_zmod_val (Fp.toZMod x)]
    rw [pow_succ,pow_two]
    rfl
  change (Fp.toZMod (LiftX.rhs x)).val = _
  rw [eq,show (7 : ZMod Fp.modulus) = ((7 : Nat) : ZMod Fp.modulus) by simp,← Nat.cast_pow,← Nat.cast_add,ZMod.val_natCast]
  rfl

private theorem root_val (x : Fp) : (LiftX.candidateY x).val = rootCandidate x.val := by
  change (Fp.toZMod ((LiftX.rhs x).pow LiftX.exponent)).val = _
  rw [Fp.toZMod_pow _ _ (by decide +kernel)]
  have cast : ((LiftX.rhs x).val : ZMod Fp.modulus) = Fp.toZMod (LiftX.rhs x) :=
    ZMod.natCast_zmod_val (Fp.toZMod (LiftX.rhs x))
  rw [← cast,← Nat.cast_pow,ZMod.val_natCast,rhs_val,rootCandidate]
  rfl

private theorem recovered (x : Fp) (odd : Bool)
    (square : rootCandidate x.val ^ 2 % prime = rhs x.val) :
    LiftX.recover x odd = some (.affine x (LiftX.chooseRoot (LiftX.candidateY x) odd)) := by
  have valid : LiftX.candidateY x * LiftX.candidateY x = LiftX.rhs x := by
    apply Fin.ext
    change ((LiftX.candidateY x).val * (LiftX.candidateY x).val) % prime = _
    rw [root_val,rhs_val,← pow_two,square]
  rw [LiftX.recover,if_pos valid]

private theorem selected (x : Fp) (odd : Bool) :
    (LiftX.chooseRoot (LiftX.candidateY x) odd).val =
      if decide (rootCandidate x.val % 2 = 1) = odd then rootCandidate x.val
      else (prime - rootCandidate x.val) % prime := by
  rw [LiftX.chooseRoot,← root_val]
  split <;> rfl

private theorem bigEndian (x : Nat) : (toBE 32 x).toList = coordinateBytes x := by
  apply List.ext_getElem
  · simp [coordinateBytes]
  · intro j hj h
    have lt : j < 32 := by simpa only [Vector.length_toList] using hj
    rw [Vector.getElem_toList,EthLib.Base.ByteOrder.getElem_toBE lt,UInt8.ofNat_mod_size]
    simp only [coordinateBytes,List.getElem_map,List.getElem_range,Nat.shiftRight_eq_div_pow,
      pow_mul]
    rfl

theorem decoded (v : Vector UInt8 33) (q : ProjectivePoint)
    (ok : liftX v[0].toNat (LiftX.xValue v) = some q) :
    ∃ bytes, Decompress.reference v = some bytes ∧
      bytes.toList = coordinateBytes q.x ++ coordinateBytes q.y := by
  refine ⟨Decompress.encode (q.x,q.y),?_,by simp only [Decompress.encode,Vector.toList_append,bigEndian]⟩
  unfold liftX at ok
  split at ok
  · rename_i admitted
    dsimp only at ok
    split at ok
    · rename_i square
      cases ok
      let x : Fp := ⟨LiftX.xValue v,admitted.2⟩
      · unfold Decompress.reference
        change (match LiftX.peer v with
          | some (.affine a b) => some (Decompress.encode (a.val,b.val))
          | _ => none) = _
        rw [LiftX.peer_eq,LiftX.parsed,dif_pos (show LiftX.xValue v < Fp.modulus from admitted.2)]
        change (match (if v[0] = 2 then LiftX.recover x false else if v[0] = 3 then LiftX.recover x true else none) with
          | some (.affine a b) => some (Decompress.encode (a.val,b.val))
          | _ => none) = some (Decompress.encode (x.val,
            if rootCandidate x.val % 2 = v[0].toNat % 2 then rootCandidate x.val
            else (prime - rootCandidate x.val) % prime))
        rcases admitted.1 with two | three
        · have tag : v[0] = 2 := UInt8.toNat_inj.mp two
          rw [if_pos tag,recovered x false square]
          simp only [selected,two]
          have parity : ∀ n : Nat, (decide (n % 2 = 1) = false) ↔ n % 2 = 0 := by
            intro n
            simp only [decide_eq_false_iff_not]
            omega
          simp only [parity]
        · have tag : v[0] = 3 := UInt8.toNat_inj.mp three
          rw [if_neg (by rw [tag];decide),if_pos tag,recovered x true square]
          simp only [selected,three,decide_eq_true_eq]
    · cases ok
  · cases ok

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open AES128GHASH.RV64 (octets)
open Arm64 (Memory)

variable {m n : Memory} {p r : BitVec 64} {a b : Config} {d e : Fn}

theorem recovered_bytes (h : Encoded m p d) (ok : a.scalar = some d) :
    ∃ bytes, Decompress.reference (LiftX.bytesAt m p) = some bytes ∧ bytes.toList = rawPoint d := by
  obtain ⟨q,hit,eq⟩ := lifted ok
  have run : liftX (LiftX.bytesAt m p)[0].toNat (LiftX.xValue (LiftX.bytesAt m p)) = some q := by
    rw [LiftX.tag_at,LiftX.coordinate_at]
    rw [← h.values.1,← h.values.2.2] at hit
    exact hit
  obtain ⟨v,decoded,values⟩ := decoded _ q run
  exact ⟨v,decoded,values.trans eq⟩

theorem same_input (left : Encoded m p d) (right : Encoded n r e)
    (pub : Public a b) (l : a.scalar = some d) (k : b.scalar = some e) :
    LiftX.bytesAt m p = LiftX.bytesAt n r := by
  have same := left.trans ((congrArg (fun x : ByteArray => x.data.toList) (pub.key_bytes l k)).trans right.symm)
  rw [compress_octets,compress_octets] at same
  have inject {x y : Vector UInt8 33} (eq : x.toArray = y.toArray) : x = y := by
    cases x; cases y; cases eq; rfl
  exact inject (congrArg List.toArray same)

theorem read_output (v : Vector UInt8 64)
    (octet : ∀ j : Fin 64, m.read8 (p + BitVec.ofNat 64 j.val) = (v.get j).toBitVec) :
    octets m p 64 = v.toList := by
  apply List.ext_getElem
  · simp [octets]
  · intro j hj hk
    have lt : j < 64 := by simpa only [Vector.length_toList] using hk
    simp only [octets,List.getElem_map,List.getElem_range,Vector.getElem_toList]
    rw [octet ⟨j,lt⟩]
    rfl

end Discv5.Init.SupplierPoint
