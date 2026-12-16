import ImportedProofs.Discv5SendMessage.Scratch

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n t u b r : Memory} {code : Address → Prop}
    {start : Word} {d : DrawSite}

theorem generator_preserved (v : l.Valid i) (g : Generator m l i start)
    (same : SameBytes m n l.stateArea) : Generator n l i start := by
  have key := same.inside (d := l.seed) (Layout.seed_regions v).1
  have counter := same.inside (d := l.cursor) (Layout.cursor_inside v)
  exact ⟨fun k => (key.octet k.val k.isLt).trans (g.seed k),
    (counter.first (Nat.le_refl 8)).trans g.cursor⟩

theorem nonce_kept (v : l.Valid i)
    (key : DrawEffect l i code m n .key (i.start+2)) (head : ScratchWrite l n t 13096 24)
    (body : DrawEffect l i code t u .message (i.start+3)) :
    SameBytes m u l.nonce := by
  have a : SameBytes m n l.nonce :=
    (key.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  have c : SameBytes n t l.nonce :=
    head.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : SameBytes t u l.nonce :=
    (body.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  exact a.trans (c.trans e)

theorem key_kept (v : l.Valid i) (head : ScratchWrite l n t 13096 24)
    (body : DrawEffect l i code t u .message (i.start+3)) :
    SameBytes n u l.probeKey := by
  have a : SameBytes n t l.probeKey :=
    head.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  have c : SameBytes t u l.probeKey :=
    (body.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  exact a.trans c

theorem probe_words (v : l.Valid i) (head : ProbeWords t l)
    (body : DrawEffect l i code t u .message (i.start+3)) :
    ProbeWords u l := by
  have kept : SameBytes t u (atOffset l.scratch 13096 24) :=
    (body.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨(kept.first (by exact Nat.le_add_right 8 16)).trans head.capacity,
    (kept.word 8 (by exact Nat.le_add_right 16 8)).trans head.offset,
    (kept.word 16 (Nat.le_refl 24)).trans head.count⟩

theorem prepare_probe (v : l.Valid i) (miss : selected i = none)
    (iv : Generated l r b (i.start+1)) (nonce : DrawEffect l i code b m .nonce (i.start+1))
    (key : DrawEffect l i code m n .key (i.start+2))
    (head : ScratchOnly l n t 13096 24) (words : ProbeWords t l)
    (body : DrawEffect l i code t u .message (i.start+3)) :
    ReadyBody u l i ∧ StateChange l r u (reference i).next (reference i).update := by
  have first := nonce_kept v key head.scratch body
  have second := key_kept v head.scratch body
  refine ⟨probe_body miss (first.initial_bytes ?_ nonce.bytes)
      (second.initial_bytes ?_ key.bytes) (probe_words v words body) ?_,?_⟩
  · change (draw i _ 12).toList.length ≤ 12
    simp
  · change (draw i _ 16).toList.length ≤ 16
    simp
  · have addr : l.probeData.base+24 = (DrawSite.message.region l).base := by
      change l.scratch.base+13096#64+24#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [addr]
    exact body.bytes
  · have finish := Generated.of_same head.state body.generated
    have combined := ((iv.trans nonce.generated).trans key.generated).trans finish
    rw [BitVec.add_assoc] at combined
    exact probe_commit miss combined

end Discv5.SendMessage
