import ImportedProofs.Discv5SendMessage.Protected

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (SameBytes)

variable {l : Layout} {i : Input} {r m n u t : Memory} {code : Address → Prop}
    {j : Nat}

theorem Preserved.refl (v : l.Valid i) (m : Memory) (code : Address → Prop) :
    Preserved l code m m := ⟨.refl _ (Layout.saved_stack v).1,fun _ _ => rfl,fun _ _ => rfl⟩

def secretPtr (l : Layout) (i : Input) := (l.encoder (selected i) 0).key
def bodyPtr (l : Layout) (i : Input) := (l.encoder (selected i) 0).message.base

theorem hit_ptrs (l : Layout) (hit : selected i = some j) :
    secretPtr l i = (l.slot j).base+72 ∧ bodyPtr l i = l.plaintext.base := by
  unfold secretPtr bodyPtr Layout.encoder
  rw [hit]
  simp only [Layout.slot_key]
  exact ⟨rfl,rfl⟩

theorem miss_ptrs (l : Layout) (miss : selected i = none) :
    secretPtr l i = l.probeKey.base ∧ bodyPtr l i = l.probeData.base := by
  unfold secretPtr bodyPtr Layout.encoder
  rw [miss]
  exact ⟨rfl,rfl⟩

theorem to_encoder (v : l.Valid i) (sep : CodeSeparate l code)
    (initial : Inputs r l i) (prepared : Prepared l i r m)
    (route : DataSame l m n)
    (words : HeaderEffect (scope l code).protected n u l.output.base 1304 0)
    (call : Changes (scope l code).protected u t l.frame.stack.Contains) :
    AtEncoder l i r t ∧ Preserved l code n t := by
  obtain ⟨effect,kept⟩ := header_write (off := 6776) v sep (by decide) (by decide) words
  obtain ⟨same,rest⟩ := call_stack v sep call
  have out : SameBytes u t l.output := same.scratch.inside (Layout.output_region v).2.1
  have size := (out.first (by change 8 ≤ 1304; decide)).trans words.data.size
  exact ⟨at_encoder v initial prepared (effect.extend route same) size,kept.trans rest⟩

theorem header_outside (v : l.Valid i) (sep : CodeSeparate l code)
    {off : Nat} (fit : off+24 ≤ 65536) :
    ∀ k : Nat, k+8 ≤ 24 → ∀ j < 8,
      ¬code (l.scratch.base+BitVec.ofNat 64 off+BitVec.ofNat 64 k+BitVec.ofNat 64 j) := by
  intro k hk j hj h
  apply (sep.text _ h).2
  rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

end Discv5.SendMessage
