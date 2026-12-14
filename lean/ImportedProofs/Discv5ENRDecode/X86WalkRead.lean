import ImportedProofs.Discv5ENRDecode.X86ActionAccept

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

open EthLib.Networking.Enr (readPairs)

theorem PairWalk.read (wf : WellFormed rows wire)
    (walk : PairWalk s off wire rows i n flags prev m last result)
    (good : result = true) (limit : n ≤ 128) :
    ∃ pairs, readPairs ((childIndices rows i rows.size).map (itemAt rows wire)) = .ok pairs ∧
      n + pairs.length ≤ 128 ∧ checkKeys pairs = .ok () ∧
      flags ||| recordRequiredMask pairs = 3#64 ∧
      ∀ p, prev = some p → ∀ item : Item, checkKeys ((wireRowBytes wire p, item) :: pairs) = .ok () := by
  induction walk with
  | @endRows i n flags prev m done _ =>
    have mask : flags = 3 := of_decide_eq_true good
    refine ⟨[], ?_, limit, rfl, ?_, fun _ _ _ => rfl⟩
    · rw [childIndices, if_neg (Nat.not_lt.mpr done)]; rfl
    · rw [mask]; rfl
  | invalid => contradiction
  | @step i n flags prev m mid last result inside ok writes tail ih =>
    obtain ⟨pairs, read, bound, _, mask, checkPrev⟩ := ih good ok.room
    let current := rowPair wire rows i
    have checked : checkKeys (current :: pairs) = .ok () := checkPrev _ rfl _
    refine ⟨current :: pairs, ?_, by rw [List.length_cons]; omega, checked, ?_, ?_⟩
    · rw [ok.uncons wf inside]
      simp only [readPairs, read, bind, Except.bind, pure, Except.pure]; rfl
    · rw [pairAction, action_mask wf ok.present] at mask
      simp only [recordRequiredMask, List.foldr_cons, current, rowPair, ← BitVec.or_assoc]
      exact mask
    · intro p h item
      have strict := ok.valid.2
      rw [h] at strict
      change keyLt (wireRowBytes wire p, item).1 current.1 at strict
      rw [checkKeys, if_pos strict]
      exact checked

end Discv5.ENRDecode.X86_64
