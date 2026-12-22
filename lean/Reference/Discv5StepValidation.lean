import Reference.Discv5StepEvents

namespace Discv5.Step

/-- The sequence partitions the declared extent, in order, without gaps.
    Sizes include the padding of their respective events. -/
inductive Checked (b : Stream) : Nat → Nat → List Event → Prop where
  | nil (p) : Checked b p 0 []
  | cons {p n es} (e : Event) (read : e = event b p)
      (size : 16 ≤ e.size) (aligned : e.size % 8 = 0)
      (valid : body b p e.size e.kind = true)
      (tail : Checked b (p + e.size) n es) : Checked b p (e.size + n) (e :: es)

variable {b : Stream} {p n : Nat} {es : List Event}

theorem Checked.extent (h : Checked b p n es) :
    (es.map Event.size).sum = n ∧ es.length * 16 ≤ n ∧ n % 8 = 0 := by
  induction h with
  | nil => simp
  | cons e _ size aligned _ _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem Checked.accept (h : Checked b p n es) : scan b p n = some es := by
  induction h with
  | nil => rw [scan,if_pos rfl]
  | @cons p n es e read size aligned valid tail ih =>
    rw [scan,if_neg (by omega),if_neg (by omega)]
    simp only [← read]
    rw [dif_pos ⟨size,aligned,by omega⟩,if_pos valid,Nat.add_sub_cancel_left,ih]
    rfl

theorem checked_of_scan (h : scan b p n = some es) : Checked b p n es := by
  induction n using Nat.strongRecOn generalizing p es with
  | ind n ih =>
  rw [scan] at h
  split at h
  · subst n
    cases h
    exact .nil p
  split at h
  · contradiction
  dsimp only at h
  split at h
  · rename_i fits
    split at h
    · rename_i valid
      obtain ⟨tail,more,rfl⟩ := Option.map_eq_some_iff.mp h
      have checked := Checked.cons (event b p) rfl fits.1 fits.2.1 valid (ih _ (by omega) more)
      rwa [Nat.add_sub_of_le fits.2.2] at checked
    contradiction
  contradiction

theorem ready_iff (scratch actions : Nat) :
    preflight scratch b n actions = .ready es ↔
      65536 ≤ scratch ∧ Checked b 0 n es ∧ room es.length ≤ actions := by
  unfold preflight
  constructor
  · intro h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    cases h
    exact ⟨by omega,checked_of_scan (by assumption),by omega⟩
  · rintro ⟨space,valid,fits⟩
    rw [if_neg (by omega),valid.accept]
    simp [Nat.not_lt.mpr fits]

theorem valid_datagram {size : Nat} (valid : body b p size 1 = true)
    (node : EthLibPacket.Networking.Discv5.NodeId) :
    (datagram b p node).Valid ∧ 56 + (datagram b p node).packet.size ≤ size := by
  simp only [body,family,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  have len : (datagram b p node).packet.size = (word b (p+48)).toNat := by
    simp [datagram,ByteArray.size]
  exact ⟨⟨valid.2,len ▸ valid.1.1.2⟩,by omega⟩

end Discv5.Step
