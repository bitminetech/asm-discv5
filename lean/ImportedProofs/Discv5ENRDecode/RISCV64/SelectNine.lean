import ImportedProofs.Discv5ENRDecode.RISCV64.FieldWidth

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {value : Record} {a : Addr} {p q : Plan} {t : CPU} {i : Nat}

def ninePlan (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) : Plan :=
  let first := plan752 linked
  if key.length = 9 then Plan.join (Plan.join first (plan758 linked)) (secpPlan linked s input key 0) else first

def nineDest (linked : LinkedImage) (name : ByteArray) :=
  if name = keySecp256k1 then linkedAddress linked + 788#64 else linkedAddress linked + 814#64

theorem row_size (fit : key.offset + key.length ≤ wire.size) :
    (wireRowBytes wire key).size = key.length := by
  rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]

theorem FieldAt.select9 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 752#64) :
    ∃ v, Selected linked u (ninePlan linked s input key) v ∧
      v.pc = nineDest linked (wireRowBytes input.bytes key) := by
  obtain ⟨test, next⟩ := f.test752 pc
  by_cases width : key.length = 9
  · rw [if_pos width] at next
    have start := selected758 (ready758 test.image next) next
    obtain ⟨here, _, zero⟩ := values758 linked (Block.at752.out linked u)
    rw [next, BitVec.add_assoc] at here
    have pre := test.join start
    obtain ⟨v, loop, target⟩ := (f.keep pre).secp_loop here width 0 zero (by decide)
    simp only [ninePlan, if_pos width]
    refine ⟨_, pre.join loop, ?_⟩
    simpa only [nineDest, full_match f.keyFit width] using target
  · have ne : wireRowBytes input.bytes key ≠ keySecp256k1 := by
      intro eq
      apply width
      rw [← row_size f.keyFit, eq]; rfl
    simp only [ninePlan, if_neg width, nineDest, if_neg ne]
    exact ⟨_, test, next.trans (if_neg width)⟩

theorem secp_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record)
    (i : Nat) (hi : i < 9) :
    (secpPlan linked s input key i).steps ≤ 8 * (9 - i) := by
  rw [secpPlan]
  split
  · split
    next h =>
      have := secp_bound linked s input key (i + 1) h
      simp only [Plan.join, plan760, plan780]
      omega
    next => simp only [Plan.join, plan760, plan780]; omega
  · simp only [plan760]; omega
termination_by 9 - i

end Discv5.ENRDecode.RISCV64
