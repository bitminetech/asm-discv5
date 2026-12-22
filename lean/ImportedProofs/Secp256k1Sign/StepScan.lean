import ImportedProofs.Secp256k1Sign.StepPending

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {stop : Word} {load : Word → Word}

theorem Pending.exhausted (h : Pending m a stop b p n) (view : WordView m load a n)
    (endList : Step.inspect load a stop = .done) : a = stop ∧ n = 0 ∧ scan b p n = some [] := by
  rw [h.inspect view,head] at endList
  have len : n = 0 := by
    split_ifs at endList
    assumption
  have pos := h.position
  subst n
  exact ⟨BitVec.eq_of_toNat_eq (by omega),rfl,by rw [scan,if_pos rfl]⟩

theorem Pending.malformed (h : Pending m a stop b p n) (view : WordView m load a n)
    (bad : Step.inspect load a stop = .malformed) : scan b p n = none := by
  rw [h.inspect view,head] at bad
  rw [scan]
  split
  next zero => rw [if_pos zero] at bad; contradiction
  next nonzero =>
    rw [if_neg nonzero] at bad
    split
    · rfl
    next room =>
      rw [if_neg room] at bad
      dsimp only
      split
      next fits => rw [if_pos fits] at bad; contradiction
      · rfl

structure Item (m : ReadByte) (a stop : Word) (b : Stream) (p n : Nat) (size kind : Word) : Prop where
  sizeRead : size = word b p
  kindRead : kind = word b (p+8)
  enough : 16 ≤ size.toNat
  align : size.toNat % 8 = 0
  fits : size.toNat ≤ n
  data : EventBytes m a b p size.toNat
  progress : a < a + size
  safe : a + size ≤ stop
  rest : Pending m (a+size) stop b (p+size.toNat) (n-size.toNat)

variable {size kind : Word}

theorem Pending.item (h : Pending m a stop b p n) (view : WordView m load a n)
    (atItem : Step.inspect load a stop = .item size kind) :
    Item m a stop b p n size kind := by
  rw [h.inspect view,head] at atItem
  split_ifs at atItem
  rename_i good
  cases atItem
  change 16 ≤ (word b p).toNat ∧ (word b p).toNat % 8 = 0 ∧ (word b p).toNat ≤ n at good
  obtain ⟨inc,fits,rest⟩ := h.advance good.1 good.2.1 good.2.2
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at inc fits rest
  exact ⟨rfl,rfl,good.1,good.2.1,good.2.2,fun i hi => h.bytes i (by omega),inc,fits,rest⟩

theorem Item.scan (h : Item m a stop b p n size kind) :
    Step.scan b p n =
      if body b p size.toNat kind.toNat then
        (Step.scan b (p+size.toNat) (n-size.toNat)).map (event b p :: ·)
      else none := by
  have room := Nat.le_trans h.enough h.fits
  have sz : (event b p).size = size.toNat := congrArg BitVec.toNat h.sizeRead.symm
  have tag : (event b p).kind = kind.toNat := congrArg BitVec.toNat h.kindRead.symm
  rw [Step.scan,if_neg (by omega),if_neg (by omega)]
  simp only [sz,tag,dif_pos, h.enough,h.align,h.fits,and_self]

end Discv5.Step
