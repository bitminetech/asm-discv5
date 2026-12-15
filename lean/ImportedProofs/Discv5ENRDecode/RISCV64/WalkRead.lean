import ImportedProofs.Discv5ENRDecode.RISCV64.ActionAccept

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open EthLib.Networking.Enr (readPairs)

theorem PairWalk.read (wf : WellFormed rows input.bytes)
    (walk : PairWalk s input rows i n flags prev m last count result)
    (good : result = true) (limit : n ≤ 128) :
    ∃ pairs, readPairs ((childIndices rows i rows.size).map (itemAt rows input.bytes)) = .ok pairs ∧
      n + pairs.length ≤ 128 ∧ checkKeys pairs = .ok () ∧
      flags ||| recordRequiredMask pairs = 3#64 ∧
      ∀ p, prev = some p → ∀ item : Item, checkKeys ((wireRowBytes input.bytes p, item) :: pairs) = .ok () := by
  induction walk with
  | @endRows i n flags prev m done =>
    have mask : flags = 3 := of_decide_eq_true good
    refine ⟨[], ?_, limit, rfl, ?_, fun _ _ _ => rfl⟩
    · rw [childIndices, if_neg (Nat.not_lt.mpr done)]; rfl
    · rw [mask]; rfl
  | invalid => contradiction
  | @step i n flags prev m mid last tally result inside ok writes tail ih =>
    obtain ⟨pairs, read, bound, _, mask, checkPrev⟩ := ih good ok.room
    let current := rowPair input.bytes rows i
    have checked : checkKeys (current :: pairs) = .ok () := checkPrev _ rfl _
    refine ⟨current :: pairs, ?_, by rw [List.length_cons]; omega, checked, ?_, ?_⟩
    · rw [ok.uncons wf inside]
      simp only [readPairs, read, bind, Except.bind, pure, Except.pure]; rfl
    · rw [action_mask_or, pairAction, action_mask wf ok.present] at mask
      simp only [recordRequiredMask, List.foldr_cons, current, rowPair, ← BitVec.or_assoc]
      exact mask
    · intro p h item
      have strict := ok.valid.2
      rw [h] at strict
      change keyLt (wireRowBytes input.bytes p, item).1 current.1 at strict
      rw [checkKeys, if_pos strict]
      exact checked

end Discv5.ENRDecode.RISCV64
