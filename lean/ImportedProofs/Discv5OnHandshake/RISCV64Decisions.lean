import ImportedProofs.Discv5OnHandshake.Selection
import ImportedProofs.Discv5OnHandshake.RISCV64LocalWrite

namespace Discv5.OnHandshake.RISCV64

open SendMessage (Layout)
open OnMessagePacket (choice)
open Arm64 (Memory)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {j off : Nat} {m n : Memory}
  {src : Source} {key : SessionKeys} {code : Word} {r : ENRDecode.CheckedRecord}

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem challenge_branch (v : l.Valid d) :
    missTarget (choice l (probe i)) =
      if (probe i).selected = none then 122 else 22 := by
  simp only [missTarget,missJump,beq_iff_eq]
  exact if_congr (challenge_zero v) rfl rfl

theorem record_branch (h : Matched l d i j off m) (dec : Decoded i) :
    absentRecordTarget (m.read64 (l.scratch.base+352)) =
      if i.record.size = 0 then 50 else 26 := by
  simp only [absentRecordTarget,absentRecordJump,beq_iff_eq]
  exact if_congr (h.empty dec) rfl rfl

theorem cached_branch (v : l.Valid d) :
    noPeerTarget (located l i) =
      if lookup i = none then 122 else 54 := by
  simp only [noPeerTarget,noPeerJump,beq_iff_eq]
  exact if_congr (located_zero v) rfl rfl

theorem decode_branch (status : Word) :
    decodeFailedTarget status =
      if status = 0 then 38 else 122 := by
  by_cases h : status = 0 <;> simp [decodeFailedTarget,decodeFailedJump,h]

theorem sender_branch :
    idMismatchTarget (identityBit i r) =
      if r.nodeId = i.sender then 45 else 122 := by
  simp only [idMismatchTarget,idMismatchJump,beq_iff_eq]
  have eq : identityBit i r = 0#64 ↔ r.nodeId ≠ i.sender := identity_zero
  by_cases yes : r.nodeId = i.sender
  · rw [if_neg (mt eq.mp (not_not.mpr yes)),if_pos yes]
  · rw [if_pos (eq.mpr yes),if_neg yes]

theorem signature_branch (h : VerifyResult l i j src m n code) :
    badIdentityTarget code = 64 ∧
      badSignatureTarget (n.read64 (verdict l).base) = 70 ↔
      IDVerify.reference (identity i j src) = .checked true := by
  rw [← h.accept]
  by_cases first : code = 0 <;>
    by_cases second : n.read64 (verdict l).base = 1 <;>
    simp [badIdentityTarget,badIdentityJump,badSignatureTarget,badSignatureJump,first,second]

theorem derivation_branch (h : KeyResult l i j m n code) :
    badKeyTarget code =
      if (DeriveKeys.reference (derivation i j)).isSome then 90 else 122 := by
  by_cases ok : code = 0
  · simp [badKeyTarget,badKeyJump,ok,h.code_ok.mp ok]
  · simp [badKeyTarget,badKeyJump,show code ≠ 0#64 from ok,mt h.code_ok.mpr ok]

theorem tag_branch (h : Outcome l i key code m) :
    badTagTarget code = 102 ↔ authenticated i key := by
  rw [← h.ok]
  by_cases ok : code = 0 <;> simp [badTagTarget,badTagJump,ok]

theorem route_branch (flag : Word) :
    cachedTarget flag = if flag = 0 then 120 else 114 := by
  simp only [cachedTarget,cachedJump,beq_iff_eq]
  rfl

end Discv5.OnHandshake.RISCV64
