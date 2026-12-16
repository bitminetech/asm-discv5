import ImportedProofs.Discv5SendMessage.Ref
import Proofs.Discv5StoreBEEthLib

namespace Discv5.SendMessage
open Random.Reference (finalCounter blockCount block outputByte)

variable (i : Input) (j : Nat)

theorem draw_byte (w : Word) {n k : Nat} (bound : k < n) :
    (draw i w n)[k] = outputByte i.seed w k := by
  simp [draw]

theorem draw_block (w : Word) {n k : Nat} (bound : k < n) (small : n ≤ 32) :
    (draw i w n)[k] = (block i.seed w).get! k := by
  rw [draw_byte _ _ bound, Random.Reference.outputByte_first _ _ _ (by omega)]

theorem one_draw (w : Word) {n : Nat} (pos : 0 < n) (small : n ≤ 32) :
    finalCounter w n = w + 1 := by
  have step : blockCount n = 1 := by unfold blockCount; omega
  rw [finalCounter,step]
  rfl

theorem session_next : (session i j).next = i.start + 2 := by
  change finalCounter (finalCounter i.start 16) 8 = _
  rw [one_draw _ (by decide) (by decide),one_draw _ (by decide) (by decide),BitVec.add_assoc]
  rfl

theorem probe_next : (probe i).next = i.start + 4 := by
  change finalCounter (finalCounter (finalCounter (finalCounter i.start 16) 12) 16) 4 = _
  simp only [one_draw _ (by decide : 0 < 4) (by decide),one_draw _ (by decide : 0 < 16) (by decide),
    one_draw _ (by decide : 0 < 12) (by decide),BitVec.add_assoc]
  rfl

theorem session_prefix :
    ((session i j).nonce.toList.take 4).map UInt8.toBitVec =
      StoreBE.encode ((i.sessions j).counter+1) 4 := by
  rw [← StoreBE.ethlibEncode_eq_encode]
  simp only [session,StoreBE.ethlibEncode,Vector.toList_append]
  rw [List.take_left' (by simp)]

theorem session_tail :
    (session i j).nonce.toList.drop 4 = (draw i (i.start+1) 8).toList := by
  simp only [session,Vector.toList_append,one_draw _ (by decide : 0 < 16) (by decide)]
  rw [List.drop_left' (by simp)]

theorem probe_material :
    (probe i).nonce = draw i (i.start+1) 12 ∧
    (probe i).key = draw i (i.start+2) 16 ∧
    (probe i).message = ⟨(draw i (i.start+3) 4).toArray⟩ := by
  simp only [probe,one_draw _ (by decide : 0 < 16) (by decide),
    one_draw _ (by decide : 0 < 12) (by decide),BitVec.add_assoc]
  exact ⟨trivial,rfl,rfl⟩

theorem probe_size : (probe i).message.size = 4 :=
  (draw i _ 4).size_toArray

theorem updated (matchSlot : selected i = some j) :
    (reference i).next = i.start + 2 ∧
    (reference i).update = some ⟨j,(i.sessions j).counter + 1,i.now + 1⟩ ∧
    (reference i).nonce = (session i j).nonce := by
  simp only [reference,material,matchSlot]
  exact ⟨session_next i j,rfl,trivial⟩

theorem unmatched (miss : selected i = none) :
    (reference i).next = i.start + 4 ∧
    (reference i).update = none ∧ (reference i).nonce = draw i (i.start+1) 12 := by
  simp only [reference,material,miss]
  exact ⟨probe_next i,rfl,(probe_material i).1⟩

end Discv5.SendMessage
