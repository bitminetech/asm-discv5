import ImportedProofs.Discv5ENRDecode.X86WalkRecord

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

variable {record : Enr} {pairs : List (ByteArray × Item)} {point : ByteArray}

structure CheckedTail (wire : ByteArray) (rows : Array Record) (record : Enr)
    (i n : Nat) (flags : Val) (prev : Option Record) (pairs : List (ByteArray × Item)) : Prop where
  view : (childIndices rows i rows.size).map (itemAt rows wire) = flatten pairs
  sorted : pairs.Pairwise (fun a b => keyLt a.1 b.1)
  member : ∀ p ∈ pairs, p ∈ record.pairs
  above : ∀ p, prev = some p → ∀ q ∈ pairs, keyLt (wireRowBytes wire p) q.1
  count : n + pairs.length ≤ 128
  required : flags ||| recordRequiredMask pairs = 3#64

theorem CheckedTail.next (input : CheckedTail wire rows record i n flags prev pairs)
    (wf : WellFormed rows wire) (inside : i < rows.size)
    (ordered : checkKeys record.pairs = .ok ())
    (identity : record.get KEY_ID = some (.bytes schemeV4))
    (publicKey : record.get keySecp256k1 = some (.bytes point)) (size : point.size = 33) :
    Admits wire rows prev i n ∧
      ∃ rest, CheckedTail wire rows record (nextIndex rows i) (n+1)
        (flags ||| (pairAction wire rows i).mask) (some (recordAt rows i)) rest := by
  obtain ⟨k, item, rest, shape, present, kind, keyAt, valueAt, tail⟩ := wirePairAt wf inside input.view
  have first : (k, item) ∈ pairs := by rw [shape]; simp
  have lookup := (pairLookup (checkKeys_pairwise ordered)).mpr (input.member _ first)
  have safe : pairAction wire rows i ≠ .reject := by
    apply action_accepted wf present
    · intro id
      rw [keyAt.symm.trans id] at lookup
      exact valueAt.trans (Option.some.inj (lookup.symm.trans identity))
    · intro secp
      rw [keyAt.symm.trans secp] at lookup
      exact ⟨point, valueAt.trans (Option.some.inj (lookup.symm.trans publicKey)), size⟩
  have valid : allowedKey wire (recordAt rows i) prev := by
    refine ⟨kind, ?_⟩
    cases h : prev with
    | none => trivial
    | some p =>
      rw [orderedKey, keyAt]
      exact input.above p h _ first
  obtain ⟨_, sorted, member, _, count, required⟩ := input
  rw [shape] at sorted member count required
  rw [List.length_cons] at count
  obtain ⟨above, later⟩ := List.pairwise_cons.mp sorted
  refine ⟨⟨valid, by omega, present, safe⟩, rest, tail, later,
    fun p h => member p (.tail _ h), ?_, by omega, ?_⟩
  · intro p eq q h
    cases eq
    rw [keyAt]
    exact above q h
  · rw [pairAction, action_mask wf present, keyAt, valueAt, BitVec.or_assoc]
    exact required

theorem PairWalk.accept (walk : PairWalk s off wire rows i n flags prev m last result)
    (wf : WellFormed rows wire) (ordered : checkKeys record.pairs = .ok ())
    (identity : record.get KEY_ID = some (.bytes schemeV4))
    (publicKey : record.get keySecp256k1 = some (.bytes point)) (size : point.size = 33)
    (input : CheckedTail wire rows record i n flags prev pairs) : result = true := by
  induction walk generalizing pairs with
  | @endRows i n flags prev m done _ =>
    have view := input.view
    rw [childIndices, if_neg (Nat.not_lt.mpr done), List.map_nil] at view
    cases pairs with
    | nil =>
      have required := input.required
      change flags ||| 0#64 = 3#64 at required
      rw [BitVec.or_zero] at required
      exact decide_eq_true required
    | cons => contradiction
  | invalid inside bad => exact False.elim (bad (input.next wf inside ordered identity publicKey size).1)
  | step inside _ _ _ ih =>
    obtain ⟨_, rest, next⟩ := input.next wf inside ordered identity publicKey size
    exact ih next

end Discv5.ENRDecode.X86_64
