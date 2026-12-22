import Reference.Discv5OnWhoareyou

namespace Discv5.OnWhoareyou

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point ofBytesBE)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Random.Reference (finalCounter blockCount)
open Discv5.RequestFind (qualifies search)

set_option maxRecDepth 23000
set_option maxHeartbeats 1700000
attribute [local irreducible] Point.mul DeriveKeys.reference IDSign.reference
  PacketEncode.reference RequestsResend.reference SendPacket.reference

variable {i : Input} {j : Nat} {pub : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}

theorem hits {s : Nat → RequestFind.Slot} {nonce : Nat → BitVec 8} {start n : Nat}
    (hit : search s nonce start n = some j) :
    start ≤ j ∧ j < start + n ∧ qualifies nonce (s j) = true ∧
      ∀ k, start ≤ k → k < j → qualifies nonce (s k) = false := by
  induction n generalizing start with
  | zero => simp [search] at hit
  | succ n ih =>
    rw [search] at hit
    split at hit
    · rename_i found
      cases hit
      exact ⟨le_rfl,by omega,found,fun _ h k => by omega⟩
    · rename_i miss
      obtain ⟨low,high,ok,first⟩ := ih hit
      refine ⟨by omega,by omega,ok,?_⟩
      intro k hk lt
      by_cases same : k = start
      · subst k
        exact Bool.eq_false_iff.mpr miss
      · exact first k (by omega) lt

theorem waiting_iff : waiting i = some j ↔ find i = some j ∧ (slots i j).marker = 1 := by
  unfold waiting
  cases h : find i with
  | none => simp
  | some k =>
    by_cases e : (slots i k).marker = 1 <;> simp [e] <;> grind

theorem waiting_bound (matchSlot : waiting i = some j) : j < 32 :=
  (hits (waiting_iff.mp matchSlot).1).2.1

theorem ignored (no : waiting i = none) : reference i = [] := by rw [reference,no]

theorem answered_once (found : find i = some j) (past : (slots i j).marker ≠ 1) :
    reference i = [] := by
  apply ignored
  simp [waiting,found]
  exact past

theorem counters (i : Input) :
    afterKey i = i.send.start + 1 ∧ afterIV i = i.send.start + 2 ∧
    afterNonce i = i.send.start + 3 := by
  simp only [afterKey,afterIV,afterNonce,finalCounter,blockCount,BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem invalid_public_key (k : Vector UInt8 32)
    (bad : ¬ (0 < ofBytesBE k.toList ∧ ofBytesBE k.toList < Fn.modulus)) :
    publicKey k = none := by
  unfold publicKey
  dsimp only
  exact dif_neg bad

theorem rejected_key (matchSlot : waiting i = some j)
    (bad : ¬ (0 < ofBytesBE (ephemeral i).toList ∧ ofBytesBE (ephemeral i).toList < Fn.modulus)) :
    reference i = [.advance (i.send.start + 1)] := by
  rw [reference,matchSlot,invalid_public_key _ bad,(counters i).1]

theorem accepted_key (matchSlot : waiting i = some j)
    (good : publicKey (ephemeral i) = some pub) :
    reference i = .advance (afterKey i) :: authenticate i j pub := by
  rw [reference,matchSlot,good]

theorem failed_derivation (matchSlot : waiting i = some j)
    (good : publicKey (ephemeral i) = some pub)
    (bad : DeriveKeys.reference (derivation i j) = none) :
    reference i = [.advance (i.send.start + 1)] := by
  rw [accepted_key matchSlot good,authenticate,bad,(counters i).1]

theorem failed_signature {err} (matchSlot : waiting i = some j)
    (good : publicKey (ephemeral i) = some pub)
    (derived : DeriveKeys.reference (derivation i j) = some keys)
    (bad : IDSign.reference (signing i pub) = .error err) :
    reference i = [.advance (i.send.start + 1)] := by
  simp only [accepted_key matchSlot good,authenticate,derived,bad,(counters i).1]

theorem signed (matchSlot : waiting i = some j)
    (good : publicKey (ephemeral i) = some pub)
    (derived : DeriveKeys.reference (derivation i j) = some keys)
    (proof : IDSign.reference (signing i pub) = .ok sig) :
    reference i = .advance (afterKey i) :: finish i j pub keys sig := by
  simp only [accepted_key matchSlot good,authenticate,derived,proof]

theorem record_size (h : i.Valid) : (attached i).size ≤ 300 := by
  unfold attached
  split
  · simpa only [ByteArray.size,Vector.size_toArray] using h.record
  · exact Nat.zero_le _

theorem header (h : i.Valid) :
    PacketEncode.authdata (packet i j pub keys sig) =
      .ok (.handshake i.send.localId ⟨(Vector.ofFn (n := 64) fun k => sig[k.val]!).toArray⟩
        ⟨pub.toArray⟩ (attached i)) := by
  simp [PacketEncode.authdata,packet,record_size h]

theorem packet_rejected {err} (bad : PacketEncode.reference (packet i j pub keys sig) = .error err) :
    finish i j pub keys sig =
      [.install (selected i) (installation i keys),.advance (afterIV i),.advance (afterNonce i)] := by
  rw [finish,bad]
  rfl

theorem session_counter (i : Input) (keys : SessionKeys) :
    (installation i keys).counter = 1 := rfl

end Discv5.OnWhoareyou
