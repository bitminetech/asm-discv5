import ImportedProofs.Secp256k1Sign.RecordPublication

namespace Discv5.RecordBuild

open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1Sign.Supplier (publish status Writes remap)
open EthLibIdentity.Cryptography.Secp256k1 (Secp256k1Error)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] signature reference digest Crypto.Secp256k1.Sign.reference

variable {m n o : Memory} {base p rc : Address} {x : Input} {sk : Vector UInt8 32}

theorem StateEffect.surround {answer : Option ByteArray} {u : Memory}
    (run : StateEffect n o base answer)
    (before : StateKept m n base) (after : StateKept o u base) :
    StateEffect m u base answer := by
  intro i inside
  have post : stateAt u base i = stateAt o base i :=
    Crypto.ARM64.Imported.read8_of_cell _ (after i inside)
  have pre : stateAt n base i = stateAt m base i :=
    Crypto.ARM64.Imported.read8_of_cell _ (before i inside)
  rw [post,run i inside]
  cases answer with
  | none => exact pre
  | some wire => simp only [stateByte,pre]

theorem Buffer.of_bytes {bs : Bytes}
    (bytes : ∀ i : Fin bs.length, m.read8 (p + BitVec.ofNat 64 i.val) = bs[i.val]) :
    Buffer m p bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    have first := bytes ⟨0,by simp⟩
    have head : m.read8 p = b := by simpa using first
    have rest : Buffer m (p + 1) xs := by
      apply ih
      intro i
      have next := bytes ⟨i.val+1,by simp⟩
      simp only [BitVec.ofNat_add, List.getElem_cons_succ] at next
      rw [BitVec.add_assoc,BitVec.add_comm (1 : Address)]
      exact next
    unfold Buffer at *
    rw [List.length_cons, Copy.ARM64.readBytes,head,rest]

def EndResult (m n : Memory) (base rc : Address) (x : Input) (sk : Vector UInt8 32) : Prop :=
  rc = BitVec.ofNat 64 (reference x sk).1 ∧ StateEffect m n base (reference x sk).2

theorem early_result (large : 233 < (payload x).length) (kept : StateKept m n base) :
    EndResult m n base 4 x sk := by
  have failed : reference x sk = (4,none) := by
    rw [← reference_eq,publish,if_pos large]
  exact ⟨by rw [failed];rfl,kept.failed (by rw [failed];decide)⟩

theorem signer_failed (fits : (payload x).length ≤ 233)
    (kept : StateKept m o base)
    (called : Writes n o p rc (signature x sk))
    (failed : remap rc ≠ 0) :
    EndResult m o base (remap rc) x sk ∧ (reference x sk).1 ∈ [2,22,23] := by
  have agree := signature_agrees x sk
  have result : reference x sk = (status (signature x sk),none) := by
    rw [← reference_eq,publish,if_neg (Nat.not_lt.mpr fits),agree.2,agree.1]
    cases e : signature x sk with
    | error => rfl
    | ok =>
      rw [called.code,e] at failed
      exact False.elim (failed rfl)
  have nonzero : (reference x sk).1 ≠ 0 := by
    intro zero
    apply failed
    rw [called.code,← show (reference x sk).1 = status (signature x sk) from congrArg Prod.fst result,zero]
    rfl
  refine ⟨⟨by rw [result];exact called.code,kept.failed nonzero⟩,?_⟩
  rw [result] at nonzero ⊢
  cases h : signature x sk with
  | error e => cases e <;> simp [status]
  | ok b => rw [h] at nonzero;exact False.elim (nonzero rfl)

theorem signer_output (called : Writes m n p rc (signature x sk)) (ok : remap rc = 0) :
    ∃ sig, signature x sk = .ok sig ∧ sig.size = 64 ∧ Buffer n p (unpack sig) := by
  rw [called.code] at ok
  cases h : signature x sk with
  | error e => rw [h] at ok; cases e <;> simp [status] at ok
  | ok sig =>
    obtain ⟨size,known⟩ := called.success sig h
    refine ⟨sig,rfl,size,Buffer.of_bytes ?_⟩
    intro i
    have fit : i.val < sig.data.size := by simpa [unpack] using i.isLt
    have eq := known ⟨i.val,fit⟩
    simpa [unpack,ByteArray.getElem_eq_getElem_data] using eq

theorem signed_result {sig : ByteArray} (fits : (payload x).length ≤ 233)
    (ok : signature x sk = .ok sig) :
    reference x sk =
      if (signed x (unpack sig)).length ≤ 300 then (0,some (pack (signed x (unpack sig)))) else (4,none) := by
  rw [← reference_eq,publish,if_neg (Nat.not_lt.mpr fits),(signature_agrees x sk).2,ok]
  simp only [Except.toOption,pack_size]

theorem too_long {sig : ByteArray} (fits : (payload x).length ≤ 233)
    (ok : signature x sk = .ok sig) (large : 300 < (signed x (unpack sig)).length)
    (kept : StateKept m n base) : EndResult m n base 4 x sk := by
  have failed := signed_result fits ok
  rw [if_neg (Nat.not_le.mpr large)] at failed
  exact ⟨by rw [failed];rfl,kept.failed (by rw [failed];decide)⟩

theorem commit_result {sig : ByteArray} {u : Memory} (fits : (payload x).length ≤ 233)
    (ok : signature x sk = .ok sig) (small : (signed x (unpack sig)).length ≤ 300)
    (before : StateKept m n base)
    (after : StateKept (published n base (signed x (unpack sig))) u base) :
    EndResult m u base 0 x sk := by
  have success := signed_result fits ok
  rw [if_pos small] at success
  rw [EndResult,success]
  exact ⟨rfl,(published_effect n base _ small).surround before after⟩

end Discv5.RecordBuild
