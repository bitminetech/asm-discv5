import ImportedProofs.Discv5OnHandshake.VerifyData

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offset_within offset_aligned offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (PacketData challengeSlot)
open PacketEncode.Layout (WellLocated)
open AES128GHASH.RV64 (octets)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {j n : Nat} {src : Source} {m : Memory}

open OnMessagePacket (Retained saves saves_inside saves_private)
open PacketEncode (SameBytes)

variable {code : Word} {t : Memory}

/-- The word is tested only after a zero status. On invalid static keys
    no old value of the scratch word can authorize a handshake. -/
structure VerifyResult (l : Layout) (i : Input) (j : Nat) (src : Source)
    (m t : Memory) (code : Word) : Prop where
  status : code = BitVec.ofNat 64 (IDVerify.status (IDVerify.reference (identity i j src)))
  checked : ∀ b, IDVerify.reference (identity i j src) = .checked b →
    t.read64 (verdict l).base = if b then 1#64 else 0#64
  invalid : IDVerify.reference (identity i j src) = .invalidKey →
    ∀ a, (verdict l).Contains a → t.read8 a = m.read8 a
  rest : ∀ a, Retained l a → ¬(verdict l).Contains a → t.read8 a = m.read8 a

theorem VerifyResult.accept (r : VerifyResult l i j src m t code) :
    code = 0 ∧ t.read64 (verdict l).base = 1 ↔ IDVerify.reference (identity i j src) = .checked true := by
  have status := r.status
  cases test : IDVerify.reference (identity i j src) with
  | invalidKey =>
    rw [test] at status
    rw [status]
    simp [IDVerify.status]
  | checked b =>
    rw [test] at status
    rw [status,r.checked _ test]
    cases b <;> simp [IDVerify.status]

theorem VerifyResult.saved (r : VerifyResult l i j src m t code) (v : l.Valid d) :
    SameBytes m t (saves l) := by
  have room := v.room
  have sub : Within (verdict l) l.scratch :=
    offset_within (off := 11016) (n := 8) v.scratch.1 (by omega) (by decide)
  exact ⟨(saves_inside v).1,fun a h => r.rest a (.inr h)
    (fun x => saves_private v h (.inl (sub.2 a x)))⟩

theorem VerifyResult.unchanged (r : VerifyResult l i j src m t code) :
    Retain l (verdict l) m t := fun a h => r.rest a (.inl h)

end Discv5.OnHandshake
