import ImportedProofs.Discv5ENRDecode.X86EndpointPatch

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

theorem ObservedEndpoints.miss (seen : ObservedEndpoints s m prior)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (eff : fieldEffect s off wire value m m' (action wire key value))
    (other : ∀ slot : EndpointSlot, wireRowBytes wire key ≠ slot.key) :
    ObservedEndpoints s m' prior := by
  have stack (z : Mem) (v : Val) : Unchanged z (localWrite s z 24 v) (outputBase s) 3208 :=
    local_output o h.outputValid (by decide)
  have kind : action wire key value = .ignore ∨ action wire key value = .identity ∨
      action wire key value = .reject ∨ action wire key value = .secp := by
    simp only [action, show wireRowBytes wire key ≠ KEY_IP from other .ipv4,
      show wireRowBytes wire key ≠ KEY_IP6 from other .ipv6, show wireRowBytes wire key ≠ KEY_UDP from other .udp4,
      show wireRowBytes wire key ≠ KEY_UDP6 from other .udp6, ↓reduceIte]
    split_ifs <;> decide
  rcases kind with act | act | act | act <;> rw [act, fieldEffect] at eff
  · exact eff.symm ▸ seen
  · rw [eff]; exact seen.same (stack _ _)
  · exact eff.symm ▸ seen
  · obtain ⟨z, before, _, keep, changes, _, rfl⟩ := eff
    have copy : ChangesOnly before z (outputBase s + BitVec.ofNat 64 32) 33 := changes
    apply ObservedEndpoints.same _ (stack _ _)
    apply (seen.same keep).transfer
    intro k w lo hi
    exact copy.subrange (by decide) (by omega) (by omega)

end Discv5.ENRDecode.X86_64
