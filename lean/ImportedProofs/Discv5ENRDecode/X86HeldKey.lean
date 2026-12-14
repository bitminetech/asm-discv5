import ImportedProofs.Discv5ENRDecode.X86StableRange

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

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : Cpu}
  {m last : Mem} {off : Nat} {flags : Val} {prev : Option Record} {result : Bool}

variable {m' : Mem} {j k len width : Nat} {pairs : List (ByteArray × Item)}
  {base : Val} {layout : LinkLayout} {a : Authority}

open Discv5.Copy.X86_64 (readBytes)

theorem Unchanged.bytes {ptr : Val} (h : Unchanged m m' ptr n) : readBytes m' ptr n = readBytes m ptr n := by
  induction n generalizing ptr with
  | zero => rfl
  | succ n ih =>
    have head := h 0 (by omega)
    simp only [BitVec.add_zero] at head
    rw [readBytes, readBytes, head]
    exact congrArg (List.cons (m.read ptr)) (ih (h.subrange (j := 1) (by omega)))

theorem key_held (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (eff : fieldEffect s off wire value m m' (action wire key value))
    (notKey : action wire key value ≠ .secp) : Unchanged m m' (compressedPtr s) 33 := by
  have flag (z : Mem) (val : Val) : Unchanged z (flagWrite s z val) (compressedPtr s) 33 :=
    word_range s z 120 _ (by decide) (by decide : 32 + 33 ≤ 3208) (by decide)
  cases act : action wire key value with
  | ignore | reject =>
    rw [act] at eff
    change m' = m at eff
    subst m'; exact fun _ _ => rfl
  | identity =>
    rw [act] at eff
    change m' = localWrite s m 24 (localRead s m 24 ||| 1) at eff
    subst m'
    exact (local_output o h.outputValid (by decide : 24 + 8 ≤ 56)).subrange
      (by decide : 32 + 33 ≤ 3208)
  | ipv4 =>
    rw [act] at eff
    change m' = flagWrite s (ipWrite s m off value) 1 at eff
    subst m'
    have change : ChangesOnly m (ipWrite s m off value) (outputBase s + BitVec.ofNat 64 80) 4 :=
      putField_only _ _ _ _
    exact (change.subrange (by decide) (by decide : 32 + 33 ≤ 3208) (by decide)).trans (flag _ 1)
  | ipv6 =>
    rw [act] at eff
    change m' = flagWrite s (ip6Write s m off value) 4 at eff
    subst m'
    have hold (z : Mem) (j : Nat) (v : Val) (lo : 65 ≤ j) (hi : j + 8 ≤ 3208) :
        Unchanged z (outputWrite s z j v) (compressedPtr s) 33 :=
      word_range s z j v hi (by decide : 32 + 33 ≤ 3208) (.inl lo)
    unfold ip6Write
    exact ((hold m 96 _ (by decide) (by decide)).trans
      (hold _ 104 _ (by decide) (by decide))).trans (flag _ 4)
  | port j mask =>
    rw [act] at eff
    obtain ⟨z, v, _, out, _, rfl⟩ := eff
    have bound := action_bounds wire key value j mask act
    have above : 65 ≤ j := by
      unfold action at act
      dsimp only at act
      split_ifs at act <;> cases act <;> decide
    exact ((out.subrange (by decide : 32 + 33 ≤ 3208)).trans
      (word_range s z j v bound (by decide) (.inl above))).trans (flag _ mask)
  | secp => exact False.elim (notKey act)

end Discv5.ENRDecode.X86_64
