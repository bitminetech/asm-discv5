import ImportedProofs.Discv5ENRDecode.RISCV64.WalkRecord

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

variable {record : Enr} {pairs : List (ByteArray × Item)} {point : ByteArray}

structure CheckedTail (wire : ByteArray) (rows : Array Record) (record : Enr)
    (i n : Nat) (flags : Addr) (prev : Option Record) (pairs : List (ByteArray × Item)) : Prop where
  view : (childIndices rows i rows.size).map (itemAt rows wire) = flatten pairs
  sorted : pairs.Pairwise (fun a b => keyLt a.1 b.1)
  member : ∀ p ∈ pairs, p ∈ record.pairs
  above : ∀ p, prev = some p → ∀ q ∈ pairs, keyLt (wireRowBytes wire p) q.1
  count : n + pairs.length ≤ 128
  required : flags ||| recordRequiredMask pairs = 3#64

theorem CheckedTail.next (checkedTail : CheckedTail input.bytes rows record i n flags prev pairs)
    (wf : WellFormed rows input.bytes) (inside : i < rows.size)
    (ordered : checkKeys record.pairs = .ok ())
    (identity : record.get KEY_ID = some (.bytes schemeV4))
    (publicKey : record.get keySecp256k1 = some (.bytes point)) (size : point.size = 33) :
    Admits input rows prev i n ∧
      ∃ rest, CheckedTail input.bytes rows record (nextIndex rows i) (n+1)
        (actionMask flags (pairAction input rows i)) (some (recordAt rows i)) rest := by
  obtain ⟨k, item, rest, shape, present, kind, keyAt, valueAt, tail⟩ := wirePairAt wf inside checkedTail.view
  have first : (k, item) ∈ pairs := by rw [shape]; simp
  have lookup := (pairLookup (checkKeys_pairwise ordered)).mpr (checkedTail.member _ first)
  have safe : pairAction input rows i ≠ .reject := by
    apply action_accepted wf present
    · intro id
      rw [keyAt.symm.trans id] at lookup
      exact valueAt.trans (Option.some.inj (lookup.symm.trans identity))
    · intro secp
      rw [keyAt.symm.trans secp] at lookup
      exact ⟨point, valueAt.trans (Option.some.inj (lookup.symm.trans publicKey)), size⟩
  have valid : allowedKey input.bytes (recordAt rows i) prev := by
    refine ⟨kind, ?_⟩
    cases h : prev with
    | none => trivial
    | some p =>
      rw [orderedKey, keyAt]
      exact checkedTail.above p h _ first
  obtain ⟨_, sorted, member, _, count, required⟩ := checkedTail
  rw [shape] at sorted member count required
  rw [List.length_cons] at count
  obtain ⟨above, later⟩ := List.pairwise_cons.mp sorted
  refine ⟨⟨valid, by omega, present, safe⟩, rest, tail, later,
    fun p h => member p (.tail _ h), ?_, by omega, ?_⟩
  · intro p eq q h
    cases eq
    rw [keyAt]
    exact above q h
  · rw [action_mask_or, pairAction, action_mask wf present, keyAt, valueAt, BitVec.or_assoc]
    exact required

theorem PairWalk.accept (walk : PairWalk s input rows i n flags prev m last count result)
    (wf : WellFormed rows input.bytes) (ordered : checkKeys record.pairs = .ok ())
    (identity : record.get KEY_ID = some (.bytes schemeV4))
    (publicKey : record.get keySecp256k1 = some (.bytes point)) (size : point.size = 33)
    (checkedTail : CheckedTail input.bytes rows record i n flags prev pairs) : result = true := by
  induction walk generalizing pairs with
  | @endRows i n flags prev m done =>
    have view := checkedTail.view
    rw [childIndices, if_neg (Nat.not_lt.mpr done), List.map_nil] at view
    cases pairs with
    | nil =>
      have required := checkedTail.required
      change flags ||| 0#64 = 3#64 at required
      rw [BitVec.or_zero] at required
      exact decide_eq_true required
    | cons => contradiction
  | invalid inside bad => exact False.elim (bad (checkedTail.next wf inside ordered identity publicKey size).1)
  | step inside _ _ _ ih =>
    obtain ⟨_, rest, next⟩ := checkedTail.next wf inside ordered identity publicKey size
    exact ih next

end Discv5.ENRDecode.RISCV64
