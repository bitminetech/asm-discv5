import ImportedProofs.Discv5ENRDecode.X86PairWritten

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

theorem port_location (eff : action wire key value = .port j mask) :
    (j = 88 ∧ mask = 2) ∨ (j = 112 ∧ mask = 8) := by
  unfold action at eff
  dsimp only at eff
  split_ifs at eff <;> cases eff <;> simp

theorem field_away (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (eff : fieldEffect s off wire value m m' (action wire key value))
    (bound : k + width ≤ 3208) (apart : (65 ≤ k ∧ k + width ≤ 80) ∨ 128 ≤ k) :
    Unchanged m m' (outputBase s + BitVec.ofNat 64 k) width := by
  have slot (z : Mem) (j : Nat) (v : Val) (lo : 80 ≤ j) (hi : j + 8 ≤ 128) :=
    word_range s z j v (by omega) bound (by omega)
  have flag (z : Mem) (val : Val) :
      Unchanged z (flagWrite s z val) (outputBase s + BitVec.ofNat 64 k) width :=
    slot z 120 _ (by decide) (by decide)
  have stack (z : Mem) (v : Val) :
      Unchanged z (localWrite s z 24 v) (outputBase s + BitVec.ofNat 64 k) width :=
    (local_output o h.outputValid (by decide : 24 + 8 ≤ 56)).subrange bound
  cases act : action wire key value <;> rw [act, fieldEffect] at eff
  case ignore | reject => subst m'; exact fun _ _ => rfl
  case identity => subst m'; exact stack _ _
  case ipv4 =>
    subst m'
    have change : ChangesOnly m (ipWrite s m off value) (outputBase s + BitVec.ofNat 64 80) 4 :=
      putField_only _ _ _ _
    exact (change.subrange (by decide) bound (by omega)).trans (flag _ 1)
  case ipv6 =>
    subst m'
    exact ((slot m 96 _ (by decide) (by decide)).trans
      (slot _ 104 _ (by decide) (by decide))).trans (flag _ 4)
  case port j mask =>
    obtain ⟨z, v, _, keep, _, rfl⟩ := eff
    have location := port_location act
    exact (keep.subrange bound).trans ((slot z j v (by omega) (by omega)).trans (flag _ mask))
  case secp =>
    obtain ⟨z, before, _, keep, changes, _, rfl⟩ := eff
    have copy : ChangesOnly before z (outputBase s + BitVec.ofNat 64 32) 33 := changes
    exact (keep.subrange bound).trans ((copy.subrange (by decide) bound (by omega)).trans (stack _ _))

end Discv5.ENRDecode.X86_64
